use ark_std::iterable::Iterable;

use crate::commit::*;

pub struct Prover {
    //input vectors
    pub x: Vec<RowVector>,
    pub y: Vec<RowVector>,
    //blinding factors
    r: RowVector,
    s: RowVector,
    t: ScalarField,
    //sum of dot_product output of inputs
    pub z: ScalarField,
    //challange from Verifier
    pub e: ScalarField,
    //randomizers
    randoms: Randomizers,
}

//the prover should receive two sets of vectors as described in the groth09 paper
//from here he will try to convince a verifier that z = Sum {xi * yi}
//where xi,yi are vectors in the two beforementioned sets
//the prover structure implements all main steps from minimal case, constant-round reduction and recursive case
impl Prover {
    //generate a prover structure for the minimal case with a product between two single vectors
    //this is used when performing constant-round reduction to minimal case
    pub fn new_minimal(
        x: RowVector,
        y: RowVector,
        r: ScalarField,
        s: ScalarField,
        t: ScalarField,
        z: ScalarField,
    ) -> Self {
        let vec_x = vec![x];
        let vec_y = vec![y];
        let vec_r = RowVector::new_from_vec(vec![r]);
        let vec_s = RowVector::new_from_vec(vec![s]);
        Self {
            x: vec_x,
            y: vec_y,
            r: vec_r,
            s: vec_s,
            t,
            z,
            e: ScalarField::from(0),
            randoms: Randomizers::default(),
        }
    }

    //generates a new prover in the recursive context with the input vectors halved
    pub fn new_recursive(&self) -> Prover {
        //case m>1
        if self.x.len() > 1 {
            let m_prime = self.x.len() / 2;
            let mut x = vec![];
            let mut y = vec![];
            let mut r = vec![];
            let mut s = vec![];

            for i in 1..=m_prime {
                x.push(self.x[2 * i - 2].sum(&self.x[2 * i - 1].scalar_product(self.e)));
                y.push(
                    self.y[2 * i - 2]
                        .scalar_product(self.e)
                        .sum(&self.y[2 * i - 1]),
                );
                r.push(self.r.at(2 * i - 2) + self.r.at(2 * i - 1) * self.e);
                s.push(self.e * self.s.at(2 * i - 2) + self.s.at(2 * i - 1));
            }
            let r = RowVector::new_from_vec(r);
            let s = RowVector::new_from_vec(s);
            let t =
                self.e * self.e * self.randoms.tl.at(0) + self.e * self.t + self.randoms.tl.at(1);
            let z = x.iter().zip(y.iter()).map(|(x, y)| x.dot_product(y)).sum();

            Prover {
                x,
                y,
                r,
                s,
                t,
                z,
                e: ScalarField::from(0),
                randoms: Randomizers::default(),
            }
        } else {
            //otherwise we are already at last step so just return prover and run minimal case steps
            Self {
                x: self.x.clone(),
                y: self.y.clone(),
                r: self.r.clone(),
                s: self.s.clone(),
                t: self.t,
                z: self.z,
                e: ScalarField::from(0),
                randoms: Randomizers::default(),
            }
        }
    }

    //generates a prover structure for a set of (x,y) vectors
    pub fn new(x: &[u64], y: &[u64], n: usize) -> Self {
        assert_eq!(x.len(), y.len());
        // assert!(n < x.len());
        assert_eq!(x.len() % n, 0);

        let mut xs = vec![];
        let mut ys = vec![];
        //n represents the number of vectors in the x,y sets
        let size = if n == 1 { x.len() } else { x.len() / n }; //compute size of each vector

        //generate first the random values for commitments and save them
        let mut rng = ark_std::test_rng();
        let r = RowVector::random(n);
        let s = RowVector::random(n);
        let t = ScalarField::rand(&mut rng);

        let mut z = ScalarField::from(0);
        for i in 0..n {
            let tmpx = RowVector::new_from_array(&x[i * size..(i + 1) * size]);
            xs.push(tmpx);
            let tmpy = RowVector::new_from_array(&y[i * size..(i + 1) * size]);
            ys.push(tmpy);
            //as rust moves tmpx and tmpy, we must use the pushed values
            z += xs[xs.len() - 1].dot_product(&ys[ys.len() - 1]);
        }

        Self {
            x: xs,
            y: ys,
            z,
            r,
            s,
            t,
            e: ScalarField::from(0),
            randoms: Randomizers::default(),
        }
    }

    pub fn get_rst(&self) -> (&RowVector, &RowVector, ScalarField) {
        (&self.r, &self.s, self.t)
    }

    pub fn set_challange(&mut self, e: ScalarField) {
        self.e = e;
    }

    //compute z as sum(xi * yi)
    pub fn vector_product(&mut self) -> ScalarField {
        let z = self
            .x
            .iter()
            .zip(self.y.iter())
            .map(|(x, y)| x.dot_product(y))
            .sum();
        self.z = z;
        z
    }

    //we return the generated Randomizers for testing purposes
    pub fn generate_randoms(&mut self) -> &Randomizers {
        //this should be used only when running the minimal case argument
        self.randoms = Randomizers::new(self.x[0].len(), 2);
        &self.randoms
    }

    pub fn generate_tl(&mut self) -> &Randomizers {
        //this should be used for constant-round reduction to minimal case
        self.randoms.generate_t(2 * self.x.len() - 1);
        //as specified in paper we must set element at position m-1 to the current t
        //in our case m is the total number of vectors we commit to
        self.randoms.update_t(self.x.len() - 1, self.t);
        &self.randoms
    }

    pub fn generate_recursive_randoms(&mut self) -> &RowVector {
        self.randoms.generate_t(2);
        &self.randoms.tl
    }

    //function that generates ad, bd, c1, c0 in the minimal case
    pub fn commit_to_randoms(&self, ck: &Generators) -> (GAffine, GAffine, GAffine, GAffine) {
        let ad = self.randoms.dx.commit(ck, self.randoms.rd);
        let bd = self.randoms.dy.commit(ck, self.randoms.sd);

        let xdy = self.x[0].dot_product(&self.randoms.dy);
        let dxy = self.randoms.dx.dot_product(&self.y[0]);
        let dxdy = self.randoms.dx.dot_product(&self.randoms.dy);

        let c1 = commit_to_scalar(xdy + dxy, ck, self.randoms.tl.at(1), self.x[0].len());
        let c0 = commit_to_scalar(dxdy, ck, self.randoms.tl.at(0), self.x[0].len());

        (ad, bd, c1, c0)
    }

    pub fn minimal_answer(&self) -> Answer {
        minimal_answer(
            self.e,
            &self.x[0],
            &self.y[0],
            self.r.at(0),
            self.s.at(0),
            self.t,
            &self.randoms,
        )
    }

    pub fn minimal_commit(&self, ck: &Generators) -> Commitment {
        minimal_commit(
            &self.x[0],
            &self.y[0],
            self.z,
            ck,
            self.r.at(0),
            self.s.at(0),
            self.t,
        )
    }

    pub fn const_round_commit(&self, ck: &Generators) -> Commitment {
        Commitment::Long(LongCommitment::new(
            &self.x,
            &self.y,
            self.z,
            ck,
            &self.r,
            &self.s,
            self.t,
            &self.randoms.tl,
        ))
    }

    //the constant_round answer actually returns the reduced openings as a new prover
    //plus a new short commitment from the reduced long commitments
    pub fn const_round_answer(&self, commit: &Commitment) -> (Prover, Commitment) {
        let m = self.x.len();
        let e = RowVector::vandermonde(self.e, m);
        let long_commit = match commit {
            Commitment::Long(x) => x,
            Commitment::Short(_) => {
                panic!("Should not pass a short type of commitment to this function!");
            }
            Commitment::Recursive(_) => {
                panic!("Should not pass a recursive type commitment to this function!");
            }
        };

        //generate all openening that use increasing order of vandermonde row of challange
        let a = G::msm(&long_commit.a, e.get_vec()).unwrap().into_affine();

        let x: RowVector = self
            .x
            .iter()
            .zip(e.get_vec().iter())
            .map(|(x, e)| x.scalar_product(*e))
            .collect::<Vec<RowVector>>()
            .iter()
            .fold(
                RowVector::new_from_vec(vec![ScalarField::from(0); self.x[0].len()]),
                |acc, x| acc.sum(x),
            );

        let r = self.r.dot_product(&e);

        //now we compute openings that use vandermonde row reversed
        let mut e = e.get_vec().clone();
        e.reverse();
        let e = RowVector::new_from_vec(e);

        let b = G::msm(&long_commit.b, e.get_vec()).unwrap().into_affine();

        let y: RowVector = self
            .y
            .iter()
            .zip(e.get_vec().iter())
            .map(|(x, e)| x.scalar_product(*e))
            .collect::<Vec<RowVector>>()
            .iter()
            .fold(
                RowVector::new_from_vec(vec![ScalarField::from(0); self.x[0].len()]),
                |acc, x| acc.sum(x),
            );

        let s = self.s.dot_product(&e);

        //finally generate openenings that use a l-size=2*m-1 vandermonde row of the challange
        let e = RowVector::vandermonde(self.e, 2 * m - 1);
        let c = G::msm(&long_commit.cl, e.get_vec()).unwrap().into_affine();
        let t = self.randoms.tl.dot_product(&e);

        let mut zl: Vec<ScalarField> = vec![];
        for l in 0..2 * m - 1 {
            if l < m {
                let range_x = 0..=l;
                let range_y = (m - 1 - l)..=(m - 1);
                zl.push(
                    range_x
                        .zip(range_y)
                        .map(|(i, j)| self.x[i].dot_product(&self.y[j]))
                        .sum(),
                );
            } else {
                let range_x = (l - (m - 1))..m;
                let range_y = 0..range_x.len();
                zl.push(
                    range_x
                        .zip(range_y)
                        .map(|(i, j)| self.x[i].dot_product(&self.y[j]))
                        .sum(),
                );
            }
        }

        let z = zl.iter().zip(e.get_vec().iter()).map(|(z, e)| z * e).sum();

        let minimal_prover = Prover::new_minimal(x, y, r, s, t, z);
        let short_commit = Commitment::Short(ShortCommitment::new(a, b, c));
        (minimal_prover, short_commit)
    }

    //this returns a commitment to the current Prover context
    //and the next prover with the x,y vectors halved
    //as described in Section 4.3 of https://iacr.org/archive/crypto2009/56770190/56770190.pdf
    pub fn recursive_round_answer(&self, ck: &Generators) -> (Prover, Commitment) {
        //even though this is called recursive by the nature of halving the inputs at each call
        //the actual call should be iterative as there must be interaction between prover and verifier
        //before jumping into the next call
        let prover = self.new_recursive();
        let commitment = RecursiveCommitment::new(
            &prover.x, &prover.y, prover.z, ck, &prover.r, &prover.s, prover.t,
        );
        (prover, Commitment::Recursive(commitment))
    }

    pub fn recursive_round_commit(&self, ck: &Generators) -> Commitment {
        if self.x.len() > 1 {
            Commitment::Long(LongCommitment::new_recursive(
                &self.x,
                &self.y,
                self.z,
                ck,
                &self.r,
                &self.s,
                self.t,
                &self.randoms.tl,
            ))
        } else {
            minimal_commit(
                &self.x[0],
                &self.y[0],
                self.z,
                ck,
                self.r.at(0),
                self.s.at(0),
                self.t,
            )
        }
    }
}

//minimal case where we commit over a pair of vectors x,y and their vector product
//and generate the commitments a,b,c for x,y,z=x*y
//see section 4.1 of the groth09 paper
pub fn minimal_commit(
    x: &RowVector,
    y: &RowVector,
    z: ScalarField,
    ck: &Generators,
    r: ScalarField,
    s: ScalarField,
    t: ScalarField,
) -> Commitment {
    Commitment::Short(ShortCommitment::compute(x, y, z, ck, r, s, t))
}

//function that generates an Answer to the Verifier challange in the minimal case argument
pub fn minimal_answer(
    e: ScalarField,
    x: &RowVector,
    y: &RowVector,
    r: ScalarField,
    s: ScalarField,
    t: ScalarField,
    randoms: &Randomizers,
) -> Answer {
    Answer::new(e, x, y, r, s, t, randoms)
}
