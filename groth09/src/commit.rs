use ark_ff::BitIteratorBE;
use ark_ff::{
    fields::{Fp64, MontBackend, MontConfig},
    Field,
};
//message space
#[derive(MontConfig, Clone, Copy)]
#[modulus = "52639"] //16-bits Field
#[generator = "2"] //we will use this as our generator
pub struct FqConfig;
pub type Fq = Fp64<MontBackend<FqConfig, 1>>;

//commitment space - should be at least 4 times bigger than message space
#[derive(MontConfig, Clone, Copy)]
#[modulus = "18446744069414584321"] //Goldilocks Field (64 bits)
#[generator = "2"] //we will use this as our generator
pub struct GConfig;
pub type G = Fp64<MontBackend<GConfig, 1>>;

pub struct Generators {
    pub g: G,
    pub h: G,
}

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct RowVector {
    v: Vec<Fq>,
}

pub struct LongCommitment {
    pub a: Vec<G>,
    pub b: Vec<G>,
    pub cl: Vec<G>,
    pub c: G,
}

pub struct ShortCommitment {
    pub a: G,
    pub b: G,
    pub c: G,
}

pub enum Commitment {
    Short(ShortCommitment),
    Long(LongCommitment),
}

//the answer must not be part of the field otherwise the commitment will not hold
//when commiting the final commitment will be part of the G group
pub struct Answer {
    pub fx: Vec<u64>,
    pub fy: Vec<u64>,
    pub rx: u64,
    pub sy: u64,
    pub tz: u64,
}

#[derive(Default, Clone)]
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
        assert!(n < GConfig::MODULUS.0[0] as usize / 100);
        let mut g = G::from(rand::random::<u64>());
        loop {
            //quickly check that we didn't get the identity element
            if g == G::from(1) {
                g = G::from(rand::random::<u64>());
            } else {
                break;
            }
        }

        let mut temp_v = vec![];
        for i in 1..=n {
            temp_v.push(Self::pow(g, i as u64));
        }

        //generate h as g^r and discard r
        //h and all generators generated from g should be independent(different)
        let mut h = Self::pow(g, rand::random::<u64>());
        loop {
            if h == G::from(1) || temp_v.contains(&h) {
                h = Self::pow(g, rand::random::<u64>());
            } else {
                break;
            }
        }
        Self { g, h }
    }

    //the naive multiply-and-square approach
    pub fn pow(base: G, exp: u64) -> G {
        let mut res = G::from(1);
        //make sure exp is part of field
        let mut base = base;
        let mut exp = exp;
        while exp > 0 {
            if exp % 2 == 1 {
                res *= base;
            }
            exp >>= 1;
            base.square_in_place();
        }
        res
    }

    //function that is used to compute a', b', c' as shown in Section 4.2 from the groth09 paper
    pub fn vec_pow(v: &Vec<G>, e: &RowVector) -> G {
        v.iter()
            .zip(e.v.iter())
            .map(|(x, y)| Self::pow(*x, ((y.0).0)[0]))
            .product()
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
            let x = pow(r, i as u64);
            v.push(x);
        }
        Self { v }
    }

    pub fn random(n: usize) -> Self {
        let v = (0..n).map(|_| Fq::from(rand::random::<u64>())).collect();
        Self { v }
    }

    pub fn commit(&self, ck: &Generators, r: Fq) -> G {
        //for now only working with 64 bits numbers
        //as I am still learning rust and the ark_ff library
        //anyway, this computes the perdersen commitment of a given RowVector
        //check https://iacr.org/archive/crypto2009/56770190/56770190.pdf
        let mut c = Generators::pow(ck.h, ((r.0).0)[0]);
        for (i, &x) in self.v.iter().enumerate() {
            let gi = Generators::pow(ck.g, i as u64 + 1);
            c *= Generators::pow(gi, ((x.0).0)[0]);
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

    pub fn modify_at(&mut self, i: usize, v: Fq) {
        self.v[i] = v;
    }

    pub fn at(&self, i: usize) -> Fq {
        self.v[i]
    }

    pub fn get_vec(&self) -> &Vec<Fq> {
        &self.v
    }

    pub fn get_raw_vec(&self) -> Vec<u64> {
        self.get_vec()
            .iter()
            .map(|x| (x.0).0[0])
            .collect::<Vec<u64>>()
    }

    pub fn raw_dot_product(&self, b: &RowVector) -> u64 {
        self.get_raw_vec()
            .iter()
            .zip(b.get_raw_vec().iter())
            .map(|(x, y)| x * y)
            .sum()
    }

    pub fn raw_hadamard(&self, b: &RowVector) -> Vec<u64> {
        self.get_raw_vec()
            .iter()
            .zip(b.get_raw_vec().iter())
            .map(|(x, y)| x * y)
            .collect::<Vec<u64>>()
    }

    pub fn raw_scalar_product(&self, a: Fq) -> Vec<u64> {
        self.get_raw_vec()
            .iter()
            .map(|&x| x * (a.0).0[0])
            .collect::<Vec<u64>>()
    }

    pub fn raw_sum(&self, b: &RowVector) -> Vec<u64> {
        self.get_raw_vec()
            .iter()
            .zip(b.get_raw_vec().iter())
            .map(|(x, y)| x + y)
            .collect::<Vec<u64>>()
    }
}

impl ShortCommitment {
    pub fn new(a: G, b: G, c: G) -> Self {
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
        let a: Vec<G> = x
            .iter()
            .zip(r.get_vec().iter())
            .map(|(x, r)| x.commit(ck, *r))
            .collect();

        let b: Vec<G> = y
            .iter()
            .zip(s.get_vec().iter())
            .map(|(y, s)| y.commit(ck, *s))
            .collect();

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

        let cl: Vec<G> = zl
            .iter()
            .zip(tl.get_vec().iter())
            .map(|(z, t)| commit_to_scalar(*z, ck, *t, x[0].len()))
            .collect();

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
        let e2 = ((e * e).0).0[0];
        let e = (e.0).0[0];
        let r = (r.0).0[0];
        let s = (s.0).0[0];
        let t = (t.0).0[0];
        let fx: Vec<u64> = x
            .get_raw_vec()
            .iter()
            .zip(randoms.dx.get_raw_vec().iter())
            .map(|(x, dx)| x * e + dx)
            .collect();
        let fy: Vec<u64> = y
            .get_raw_vec()
            .iter()
            .zip(randoms.dy.get_raw_vec().iter())
            .map(|(y, dy)| y * e + dy)
            .collect();
        let rx = e * r + (randoms.rd.0).0[0];
        let sy = e * s + (randoms.sd.0).0[0];
        let tz = e2 * t + e * (randoms.tl.at(1).0).0[0] + (randoms.tl.at(0).0).0[0];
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

pub fn commit_to_scalar(z: Fq, ck: &Generators, r: Fq, n: usize) -> G {
    let mut c = Generators::pow(ck.h, ((r.0).0)[0]);
    for i in 1..=n {
        let gi = Generators::pow(ck.g, i as u64);
        c *= Generators::pow(gi, ((z.0).0)[0]);
    }
    c
}

//the naive multiply-and-square approach from ark_ff
//this one is used for thr Fq field
pub fn pow(base: Fq, exp: u64) -> Fq {
    let mut res = Fq::from(1);
    //make sure exp is part of field
    let mut base = base;
    let mut exp = exp;
    while exp > 0 {
        if exp % 2 == 1 {
            res *= base;
        }
        exp >>= 1;
        base.square_in_place();
    }
    res
}
