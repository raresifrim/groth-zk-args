use ark_ff::BitIteratorBE;
use ark_ff::{
    fields::{Fp64, MontBackend, MontConfig},
    Field,
};

#[derive(MontConfig, Clone, Copy)]
#[modulus = "9999991"] //must be a prime number
#[generator = "2"] //we will use this as our generator
pub struct FqConfig;
pub type Fq = Fp64<MontBackend<FqConfig, 1>>;

pub struct Generators {
    pub g: Fq,
    pub h: Fq,
}

#[derive(Default)]
pub struct RowVector {
    v: Vec<Fq>,
}

pub struct LongCommitment {
    pub a: RowVector,
    pub b: RowVector,
    pub cl: RowVector,
    pub c: Fq,
}

pub struct ShortCommitment {
    pub a: Fq,
    pub b: Fq,
    pub c: Fq,
}

pub enum Commitment {
    Short(ShortCommitment),
    Long(LongCommitment),
}

pub struct Answer {
    pub fx: RowVector,
    pub fy: RowVector,
    pub rx: Fq,
    pub sy: Fq,
    pub tz: Fq,
}

#[derive(Default)]
pub struct Randomizers {
    pub dx: RowVector,
    pub dy: RowVector,
    pub rd: Fq,
    pub sd: Fq,
    pub tl: RowVector,
}

impl Generators {
    pub fn new(n: usize) -> Self {
        //we create our generators based on the size of our input
        //as order of G is prime, any number inside G except 1 will generate the entire group
        //make sure that the size of our input is much smaller than the order of our generators
        assert!(n < FqConfig::MODULUS.0[0] as usize / 10);
        let mut g = Fq::from(rand::random::<u64>());
        loop {
            //quickly check that we didn't get the identity element
            if g == Fq::from(1) {
                g = Fq::from(rand::random::<u64>());
            } else {
                break;
            }
        }

        let mut temp_v = vec![];
        for i in 1..=n {
            temp_v.push(pow(g, i as u64));
        }

        //generate h as g^r and discard r
        //h and all generators generated from g should be independent(different)
        let mut h = pow(g, rand::random::<u64>());
        loop {
            if h == Fq::from(1) || temp_v.contains(&h) {
                h = pow(g, rand::random::<u64>());
            } else {
                break;
            }
        }
        Self { g, h }
    }
}

impl RowVector {
    pub fn new_from_array(v: &[u64]) -> Self {
        let gv: Vec<Fq> = v.iter().map(|&x| Fq::from(x)).collect();
        Self { v: gv }
    }

    pub fn new_from_vec(v: Vec<Fq>) -> Self {
        Self { v }
    }

    pub fn len(&self) -> usize {
        self.v.len()
    }
    //generate a row from the Vandermonde matrix given a random challenge
    pub fn vandermonde(r: Fq, n: usize) -> Self {
        let mut v: Vec<Fq> = vec![];
        for i in 0..n {
            let x = Fq::from(pow(r, i as u64));
            v.push(x);
        }
        Self { v }
    }

    pub fn random(n: usize) -> Self {
        let v = (0..n).map(|_| Fq::from(rand::random::<u64>())).collect();
        Self { v }
    }

    pub fn commit(&self, ck: &Generators, r: Fq) -> Fq {
        //for now only working with 64 bits numbers
        //as I am still learning rust and the ark_ff library
        //anyway, this computes the perdersen commitment of a given RowVector
        //check https://iacr.org/archive/crypto2009/56770190/56770190.pdf
        let mut c = Fq::from(pow(ck.h, ((r.0).0)[0]));
        for (i, &x) in self.v.iter().enumerate() {
            c *= Fq::from(pow(ck.g, (i + 1) as u64 * ((x.0).0)[0]));
        }
        c
    }

    pub fn dot_product(&self, b: &RowVector) -> Fq {
        self.v.iter().zip(b.v.iter()).map(|(x, y)| x * y).sum()
    }

    pub fn hadamard(&self, b: &RowVector) -> RowVector {
        let v: Vec<Fq> = self.v.iter().zip(b.v.iter()).map(|(x, y)| x * y).collect();
        RowVector { v }
    }

    pub fn scalar_product(&self, a: Fq) -> RowVector {
        let v: Vec<Fq> = self.v.iter().map(|&x| x * a).collect();
        RowVector { v }
    }

    pub fn sum(&self, b: &RowVector) -> RowVector {
        let v: Vec<Fq> = self.v.iter().zip(b.v.iter()).map(|(x, y)| x + y).collect();
        RowVector { v }
    }

    //function that is used to compute a', b', c' as shown in Section 4.2 from the groth09 paper
    pub fn vec_pow(&self, e: &RowVector) -> Fq {
        self.v
            .iter()
            .zip(e.v.iter())
            .map(|(x, y)| pow(*x, ((y.0).0)[0]))
            .product()
    }

    pub fn modify_at(&mut self, i: usize, v: Fq) {
        self.v[i] = v;
    }

    pub fn at(&self, i: usize) -> Fq {
        self.v[i]
    }

    pub fn get_vec(&self) -> Vec<Fq> {
        self.v.clone()
    }
}

impl ShortCommitment {
    pub fn new(a: Fq, b: Fq, c: Fq) -> Self {
        Self { a, b, c }
    }

    pub fn compute(
        x: &RowVector,
        y: &RowVector,
        z: Fq,
        ck: &Generators,
        r: Fq,
        s: Fq,
        t: Fq,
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
        z: Fq,
        ck: &Generators,
        r: &RowVector,
        s: &RowVector,
        t: Fq,
        tl: &RowVector,
    ) -> Self {
        let a = RowVector::new_from_vec(
            x.iter()
                .zip(r.get_vec().iter())
                .map(|(x, r)| x.commit(ck, *r))
                .collect(),
        );

        let b = RowVector::new_from_vec(
            y.iter()
                .zip(s.get_vec().iter())
                .map(|(y, s)| y.commit(ck, *s))
                .collect(),
        );

        let c = commit_to_scalar(z, ck, t, x[0].len());

        let m = a.len();
        let mut zl: Vec<Fq> = vec![];
        for l in 0..2 * m - 1 {
            let mut z = Fq::from(0);
            for i in 0..=l {
                z += x[l - i].dot_product(&y[m - 1 - i])
            }
            zl.push(z);
        }

        let cl = RowVector::new_from_vec(
            zl.iter()
                .zip(tl.get_vec().iter())
                .map(|(z, t)| commit_to_scalar(*z, ck, *t, x[0].len()))
                .collect(),
        );

        Self { a, b, c, cl }
    }
}

impl Answer {
    pub fn new(
        e: Fq,
        x: &RowVector,
        y: &RowVector,
        r: Fq,
        s: Fq,
        t: Fq,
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
        let dx = RowVector::random(n);
        let dy = RowVector::random(n);
        let tl = RowVector::random(l);
        let rd = Fq::from(rand::random::<u64>());
        let sd = Fq::from(rand::random::<u64>());
        Self { dx, dy, rd, sd, tl }
    }

    //tl array should be generated in constant-round reduction
    pub fn generate_t(&mut self, l: usize) {
        self.tl = RowVector::random(l);
    }

    //and afterwards updated at position m-1
    pub fn update_t(&mut self, i: usize, v: Fq) {
        self.tl.modify_at(i, v);
    }
}

pub fn commit_to_scalar(z: Fq, ck: &Generators, r: Fq, n: usize) -> Fq {
    let mut c = Fq::from(pow(ck.h, ((r.0).0)[0]));
    for i in 1..=n {
        c *= Fq::from(pow(ck.g, i as u64 * ((z.0).0)[0]));
    }
    c
}

//the naive multiply-and-square approach from ark_ff
pub fn pow(base: Fq, exp: u64) -> Fq {
    let mut res = Fq::from(1);
    for i in BitIteratorBE::without_leading_zeros([exp]) {
        res.square_in_place();
        if i {
            res *= base;
        }
    }
    res
}
