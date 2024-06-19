pub use ark_ec::{AffineRepr, CurveGroup, Group, VariableBaseMSM};
pub use ark_ff::{fields::MontConfig, BitIteratorBE, Field, One};
use ark_std::iterable::Iterable;
pub use ark_std::UniformRand;
pub use ark_test_curves::bls12_381::{Fr as ScalarField, G1Affine as GAffine, G1Projective as G};

pub struct Generators {
    pub g: GAffine,
    pub h: GAffine,
}

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct RowVector {
    v: Vec<ScalarField>,
}

pub struct LongCommitment {
    pub a: Vec<GAffine>,
    pub b: Vec<GAffine>,
    pub cl: Vec<GAffine>,
    pub c: GAffine,
}

pub struct RecursiveCommitment {
    pub a: Vec<GAffine>,
    pub b: Vec<GAffine>,
    pub c: GAffine,
}

pub struct ShortCommitment {
    pub a: GAffine,
    pub b: GAffine,
    pub c: GAffine,
}

pub enum Commitment {
    Short(ShortCommitment),
    Long(LongCommitment),
    Recursive(RecursiveCommitment),
}

//the answer must not be part of the field otherwise the commitment will not hold
//when commiting the final commitment will be part of the G group
pub struct Answer {
    pub fx: RowVector,
    pub fy: RowVector,
    pub rx: ScalarField,
    pub sy: ScalarField,
    pub tz: ScalarField,
}

#[derive(Default, Clone)]
pub struct Randomizers {
    pub dx: RowVector,
    pub dy: RowVector,
    pub rd: ScalarField,
    pub sd: ScalarField,
    pub tl: RowVector,
}

impl Generators {
    pub fn new(n: usize) -> Self {
        let mut rng = ark_std::test_rng();
        let g = GAffine::generator();
        let h = ScalarField::rand(&mut rng);
        let mut h = g * h;
        //make sure h will not be equal to any of the possible Gi
        loop {
            let mut temp_vec: Vec<G> = vec![];
            for i in 1..=n {
                temp_vec.push(g * ScalarField::from(i as u64));
            }
            if !temp_vec.contains(&h) {
                break;
            } else {
                h = g * ScalarField::rand(&mut rng);
            }
        }
        let h = h.into_affine();
        Self { g, h }
    }
}

impl RowVector {
    pub fn new_from_array(v: &[u64]) -> Self {
        let gv: Vec<ScalarField> = v.iter().map(|&x| ScalarField::from(x)).collect();
        Self { v: gv }
    }

    pub fn new_from_vec(v: Vec<ScalarField>) -> Self {
        Self { v }
    }

    pub fn len(&self) -> usize {
        self.v.len()
    }
    //generate a row from the Vandermonde matrix given a random challenge
    pub fn vandermonde(r: ScalarField, n: usize) -> Self {
        let mut v: Vec<ScalarField> = vec![];
        for i in 0..n {
            let x = pow(r, i as u64);
            v.push(x);
        }
        Self { v }
    }

    pub fn random(n: usize) -> Self {
        let mut rng = ark_std::test_rng();
        let v = (0..n).map(|_| ScalarField::rand(&mut rng)).collect();
        Self { v }
    }

    pub fn commit(&self, ck: &Generators, r: ScalarField) -> GAffine {
        //this computes the perdersen commitment of a given RowVector
        //check https://iacr.org/archive/crypto2009/56770190/56770190.pdf
        //here we use to Elliptic Curve groups for commitment space
        let mut c = ck.h * r;
        let mut bases = vec![];
        for i in 1..=self.v.len() {
            bases.push((ck.g * ScalarField::from(i as u64)).into_affine());
        }
        c += G::msm(&bases, &self.v).unwrap();
        c.into_affine()
    }

    pub fn dot_product(&self, b: &RowVector) -> ScalarField {
        self.v.iter().zip(b.v.iter()).map(|(x, y)| x * y).sum()
    }

    pub fn hadamard(&self, b: &RowVector) -> RowVector {
        let v: Vec<ScalarField> = self.v.iter().zip(b.v.iter()).map(|(x, y)| x * y).collect();
        RowVector { v }
    }

    pub fn scalar_product(&self, a: ScalarField) -> RowVector {
        let v: Vec<ScalarField> = self.v.iter().map(|x| *x * a).collect();
        RowVector { v }
    }

    pub fn sum(&self, b: &RowVector) -> RowVector {
        let v: Vec<ScalarField> = self.v.iter().zip(b.v.iter()).map(|(x, y)| x + y).collect();
        RowVector { v }
    }

    pub fn modify_at(&mut self, i: usize, v: ScalarField) {
        self.v[i] = v;
    }

    pub fn at(&self, i: usize) -> ScalarField {
        self.v[i]
    }

    pub fn get_vec(&self) -> &Vec<ScalarField> {
        &self.v
    }
}

impl ShortCommitment {
    pub fn new(a: GAffine, b: GAffine, c: GAffine) -> Self {
        Self { a, b, c }
    }

    pub fn compute(
        x: &RowVector,
        y: &RowVector,
        z: ScalarField,
        ck: &Generators,
        r: ScalarField,
        s: ScalarField,
        t: ScalarField,
    ) -> Self {
        let a = x.commit(ck, r);
        let b = y.commit(ck, s);
        let c = commit_to_scalar(z, ck, t, x.len());
        Self { a, b, c }
    }
}

impl LongCommitment {
    pub fn new(
        x: &[RowVector],
        y: &[RowVector],
        z: ScalarField,
        ck: &Generators,
        r: &RowVector,
        s: &RowVector,
        t: ScalarField,
        tl: &RowVector,
    ) -> Self {
        let a: Vec<GAffine> = x
            .iter()
            .zip(r.get_vec().iter())
            .map(|(x, r)| x.commit(ck, *r))
            .collect();

        let b: Vec<GAffine> = y
            .iter()
            .zip(s.get_vec().iter())
            .map(|(y, s)| y.commit(ck, *s))
            .collect();

        let c = commit_to_scalar(z, ck, t, x[0].len());

        let m = x.len();
        let mut zl: Vec<ScalarField> = vec![];
        for l in 0..2 * m - 1 {
            if l < m {
                let range_x = 0..=l;
                let range_y = (m - 1 - l)..=(m - 1);
                zl.push(
                    range_x
                        .zip(range_y)
                        .map(|(i, j)| x[i].dot_product(&y[j]))
                        .sum(),
                );
            } else {
                let range_x = (l - (m - 1))..m;
                let range_y = 0..range_x.len();
                zl.push(
                    range_x
                        .zip(range_y)
                        .map(|(i, j)| x[i].dot_product(&y[j]))
                        .sum(),
                );
            }
        }

        assert_eq!(zl[m - 1], z);

        let cl: Vec<GAffine> = zl
            .iter()
            .zip(tl.get_vec().iter())
            .map(|(z, t)| commit_to_scalar(*z, ck, *t, x[0].len()))
            .collect();
        Self { a, b, c, cl }
    }

    pub fn new_recursive(
        x: &[RowVector],
        y: &[RowVector],
        z: ScalarField,
        ck: &Generators,
        r: &RowVector,
        s: &RowVector,
        t: ScalarField,
        tl: &RowVector,
    ) -> Self {
        //here we compute both pairs of commitments at once:
        //first pair is the classic a,b,c commitments to x,y,z
        //second pair wil be cl and cu which correspond to
        //the lower and upper corners of the matrix of all the possible products
        //see Section 4.3 https://iacr.org/archive/crypto2009/56770190/56770190.pdf
        let a: Vec<GAffine> = x
            .iter()
            .zip(r.get_vec().iter())
            .map(|(x, r)| x.commit(ck, *r))
            .collect();

        let b: Vec<GAffine> = y
            .iter()
            .zip(s.get_vec().iter())
            .map(|(y, s)| y.commit(ck, *s))
            .collect();

        let c = commit_to_scalar(z, ck, t, x[0].len());

        //compute c_upper and c_lower as shown in Section 4.3
        let m_prime = x.len() / 2;
        let cl: ScalarField = (1..=m_prime)
            .map(|i| x[2 * i - 1].dot_product(&y[2 * i - 2]))
            .sum();
        let cl = commit_to_scalar(cl, ck, tl.at(0), x[0].len());
        let cu: ScalarField = (1..=m_prime)
            .map(|i| x[2 * i - 2].dot_product(&y[2 * i - 1]))
            .sum();
        let cu = commit_to_scalar(cu, ck, tl.at(1), x[0].len());

        let cl: Vec<GAffine> = vec![cl, cu];
        Self { a, b, c, cl }
    }
}

impl RecursiveCommitment {
    pub fn new(
        x: &[RowVector],
        y: &[RowVector],
        z: ScalarField,
        ck: &Generators,
        r: &RowVector,
        s: &RowVector,
        t: ScalarField,
    ) -> Self {
        let a: Vec<GAffine> = x
            .iter()
            .zip(r.get_vec().iter())
            .map(|(x, r)| x.commit(ck, *r))
            .collect();

        let b: Vec<GAffine> = y
            .iter()
            .zip(s.get_vec().iter())
            .map(|(y, s)| y.commit(ck, *s))
            .collect();

        let c = commit_to_scalar(z, ck, t, x[0].len());

        Self { a, b, c }
    }
}

impl Answer {
    pub fn new(
        e: ScalarField,
        x: &RowVector,
        y: &RowVector,
        r: ScalarField,
        s: ScalarField,
        t: ScalarField,
        randoms: &Randomizers,
    ) -> Self {
        let fx = x.scalar_product(e).sum(&randoms.dx);
        let fy = y.scalar_product(e).sum(&randoms.dy);
        let rx = e * r + randoms.rd;
        let sy = e * s + randoms.sd;
        let tz = e * e * t + e * randoms.tl.at(1) + randoms.tl.at(0);
        Self { fx, fy, rx, sy, tz }
    }
}

impl Randomizers {
    //generates andomizers for the minimal case argument
    pub fn new(n: usize, l: usize) -> Self {
        let mut rng = ark_std::test_rng();
        let dx = RowVector::random(n);
        let dy = RowVector::random(n);
        let tl = RowVector::random(l);
        let rd = ScalarField::rand(&mut rng);
        let sd = ScalarField::rand(&mut rng);
        Self { dx, dy, rd, sd, tl }
    }

    //tl array should be generated in constant-round reduction
    pub fn generate_t(&mut self, l: usize) {
        self.tl = RowVector::random(l);
    }

    //and afterwards updated at position m-1
    pub fn update_t(&mut self, i: usize, v: ScalarField) {
        self.tl.modify_at(i, v);
    }
}

pub fn commit_to_scalar(z: ScalarField, ck: &Generators, r: ScalarField, n: usize) -> GAffine {
    let mut c = ck.h * r;
    let mut bases = vec![];
    let mut scalars = vec![];
    for i in 1..=n {
        bases.push((ck.g * ScalarField::from(i as u64)).into_affine());
        scalars.push(z);
    }
    c += G::msm(&bases, &scalars).unwrap();
    c.into_affine()
}

//the exp should be bounded by the number of elements in our vectors
//we should not expect vectors that would require more a length greater than 64bits
fn pow(base: ScalarField, exp: u64) -> ScalarField {
    let mut res = ScalarField::one();

    for i in BitIteratorBE::without_leading_zeros([exp]) {
        res.square_in_place();

        if i {
            res *= base;
        }
    }
    res
}
