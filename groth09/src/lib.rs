mod commit;
mod prover;
#[cfg(test)]
mod tests {

    use std::borrow::Borrow;
    use std::borrow::BorrowMut;

    use self::commit::*;
    use self::prover::*;
    use super::*;

    fn commit_to_vector(v: &[ScalarField], r: ScalarField, ck: &Generators) -> GAffine {
        let mut c = ck.h * r;
        let mut bases = vec![];
        for i in 1..=v.len() {
            bases.push((ck.g * ScalarField::from(i as u64)).into_affine());
        }
        c += G::msm(&bases, v).unwrap();
        c.into_affine()
    }

    #[test]
    fn test_generators() {
        //as this is a mock-up implementation we don't expect large inputs
        let n = 100;
        let ck = Generators::new(n);
        let mut temp_v = vec![];
        for i in 1..=n {
            temp_v.push(ck.g * ScalarField::from(i as u64));
        }

        assert!(!ck.g.is_zero());
        assert!(!ck.h.is_zero());
        assert!(!temp_v.contains(&ck.h.into_group()));

        let mut rng = ark_std::test_rng();
        let r = ScalarField::rand(&mut rng);
        let e = ScalarField::rand(&mut rng);
        let e_plus_r = e + r;
        //check that homomorphic property holds in both generators
        assert_eq!(ck.g * e_plus_r, ck.g * e + ck.g * r);
        assert_eq!(ck.h * e_plus_r, ck.h * e + ck.h * r);
    }

    #[test]
    fn test_minimal_case() {
        //test for vectors of 100 elements each
        let n = 100;
        let ck = Generators::new(n);

        let mut x = vec![];
        let mut y = vec![];
        for _ in 0..n {
            x.push(rand::random::<u64>());
            y.push(rand::random::<u64>());
        }

        //pass x,y as u64 slices
        let mut prover = Prover::new(&x, &y, 1);
        //now convert x,y to Fq slices for further testing
        let x: Vec<ScalarField> = x.iter().map(|x| ScalarField::from(*x)).collect();
        let y: Vec<ScalarField> = y.iter().map(|x| ScalarField::from(*x)).collect();
        //check if z is computed correctly
        //compute z
        let z: ScalarField = x.iter().zip(y.iter()).map(|(x, y)| x * y).sum();
        assert_eq!(z, prover.vector_product());

        //generate commitments and test them
        let commitments = match prover.minimal_commit(&ck) {
            Commitment::Short(x) => x,
            Commitment::Long(_) => panic!("Expected to receive a Short Commitment here!"),
        };
        let (r, s, t) = prover.get_rst();
        let r = r.at(0);
        let s = s.at(0);
        let a = commit_to_vector(&x, r, &ck);
        let b = commit_to_vector(&y, s, &ck);
        let c = commit_to_scalar(z, &ck, t, n);
        assert_eq!(a, commitments.a);
        assert_eq!(b, commitments.b);
        assert_eq!(c, commitments.c);

        //generate randomizers and commit to them
        let rands = prover.generate_randoms().clone();
        let (ad, bd, c1, c0) = prover.commit_to_randoms(&ck);
        assert_eq!(ad, commit_to_vector(rands.dx.get_vec(), rands.rd, &ck));
        assert_eq!(bd, commit_to_vector(rands.dy.get_vec(), rands.sd, &ck));
        let c1_scalar: ScalarField = x
            .iter()
            .zip(rands.dy.get_vec().iter())
            .map(|(x, y)| x * y)
            .sum();
        let c1_scalar: ScalarField = c1_scalar
            + rands
                .dx
                .get_vec()
                .iter()
                .zip(y.iter())
                .map(|(x, y)| x * y)
                .sum::<ScalarField>();
        assert_eq!(
            c1,
            commit_to_scalar(c1_scalar, &ck, rands.tl.at(1), x.len())
        );
        let c0_scalar = rands
            .dx
            .get_vec()
            .iter()
            .zip(rands.dy.get_vec().iter())
            .map(|(x, y)| x * y)
            .sum();
        assert_eq!(
            c0,
            commit_to_scalar(c0_scalar, &ck, rands.tl.at(0), x.len())
        );

        //generate Verifier challenge
        let e = ScalarField::from(rand::random::<u64>());
        prover.set_challange(e);

        //answer to Verifier challenge
        let answer = prover.minimal_answer();

        //check arguments
        //com(fx;rx) = com(ex;er) * com(dx;rd) as per Pedersen commitment property
        //a^e = com(ex;er) = com(x;r)^e
        //a^e * ad = com(ex;er) * com(dx;rd)
        let ex: Vec<ScalarField> = x.iter().map(|&x| x * e).collect();
        let er = r * e;
        let ae = a * e;
        let ae_ad = ae + ad;
        assert_eq!(ae, commit_to_vector(&ex, er, &ck));
        assert_eq!(
            ae + ad,
            commit_to_vector(&ex, er, &ck) + rands.dx.commit(&ck, rands.rd)
        );
        let com_fx = commit_to_vector(answer.fx.get_vec(), answer.rx, &ck);
        assert_eq!(ae_ad, com_fx);

        //skip extra checks for these arguments and check final equality directly
        //if this equality checks than all other extra checks are also true
        let be_bd = b * e + bd;
        let com_fy = commit_to_vector(answer.fy.get_vec(), answer.sy, &ck);
        assert_eq!(be_bd, com_fy);

        let fxfy: ScalarField = answer
            .fx
            .get_vec()
            .iter()
            .zip(answer.fy.get_vec().iter())
            .map(|(&x, &y)| x * y)
            .sum();
        let fxfy = commit_to_scalar(fxfy, &ck, answer.tz, n);
        let e2 = e * e;
        let cc1c0 = c * e2 + c1 * e + c0;
        assert_eq!(cc1c0, fxfy);
    }

    #[test]
    fn test_const_roud_case() {
        let n = 100;
        let m = 10;
        let ck = Generators::new(n);

        let mut x = vec![];
        let mut y = vec![];
        for _ in 0..m {
            for _ in 0..n {
                x.push(rand::random::<u64>());
                y.push(rand::random::<u64>());
            }
        }

        //pass x,y as u64 slices
        let mut prover = Prover::new(&x, &y, m);
        let (r, s, t) = prover.get_rst();
        //as we provide references to r and s we need to clone them locally
        //in order to avoid borrow checker for testing purposes
        let (r, s) = (r.clone(), s.clone());
        //now convert x,y to Fq slices for further testing
        let x: Vec<ScalarField> = x.iter().map(|x| ScalarField::from(*x)).collect();
        let y: Vec<ScalarField> = y.iter().map(|x| ScalarField::from(*x)).collect();
        //check if z is computed correctly
        //compute z
        let z: ScalarField = x.iter().zip(y.iter()).map(|(x, y)| x * y).sum();
        assert_eq!(z, prover.z);
        assert_eq!(z, prover.vector_product());

        //generate commitments and test them
        //tl list of randomizers must be generated before commitments
        let tl = prover.generate_tl();
        assert_eq!(tl.tl.at(m - 1), t);
        let commitments = match prover.const_round_commit(&ck) {
            Commitment::Short(_) => panic!("Expected to receive a Long Commitment here!"),
            Commitment::Long(x) => x,
        };

        let mut a = vec![];
        let mut b = vec![];
        for i in 0..m {
            a.push(commit_to_vector(&x[i * n..(i + 1) * n], r.at(i), &ck));
            b.push(commit_to_vector(&y[i * n..(i + 1) * n], s.at(i), &ck));
            assert_eq!(a[i], commitments.a[i]);
            assert_eq!(b[i], commitments.b[i]);
        }
        let c = commit_to_scalar(z, &ck, t, n);
        assert_eq!(c, commitments.c);
        assert_eq!(c, commitments.cl[m - 1]);

        let e = ScalarField::from(rand::random::<u64>());
        prover.set_challange(e);

        let (mut prover, commitments) = prover.const_round_answer(&Commitment::Long(commitments));
        let commitments = match commitments {
            Commitment::Short(x) => x,
            Commitment::Long(_) => panic!("Expected to receive a Short Commitment here!"),
        };

        //from here we run the same assertions as with minimal_case test
        //could have write a function, but I am too lazy
        let x = prover.x[0].clone();
        let y = prover.y[0].clone();
        let z: ScalarField = x
            .get_vec()
            .iter()
            .zip(y.get_vec().iter())
            .map(|(x, y)| x * y)
            .sum();
        assert_eq!(z, prover.z);

        let (r, s, t) = prover.get_rst();
        let r = r.at(0);
        let s = s.at(0);
        let a = commit_to_vector(x.get_vec(), r, &ck);
        let b = commit_to_vector(y.get_vec(), s, &ck);
        let c = commit_to_scalar(z, &ck, t, n);
        assert_eq!(a, commitments.a);
        assert_eq!(b, commitments.b);
        assert_eq!(c, commitments.c);

        //generate randomizers and commit to them
        let rands = prover.generate_randoms().clone();
        let (ad, bd, c1, c0) = prover.commit_to_randoms(&ck);
        assert_eq!(ad, commit_to_vector(rands.dx.get_vec(), rands.rd, &ck));
        assert_eq!(bd, commit_to_vector(rands.dy.get_vec(), rands.sd, &ck));
        let c1_scalar: ScalarField = x
            .get_vec()
            .iter()
            .zip(rands.dy.get_vec().iter())
            .map(|(x, y)| x * y)
            .sum();
        let c1_scalar: ScalarField = c1_scalar
            + rands
                .dx
                .get_vec()
                .iter()
                .zip(y.get_vec().iter())
                .map(|(x, y)| x * y)
                .sum::<ScalarField>();
        assert_eq!(
            c1,
            commit_to_scalar(c1_scalar, &ck, rands.tl.at(1), x.len())
        );
        let c0_scalar = rands
            .dx
            .get_vec()
            .iter()
            .zip(rands.dy.get_vec().iter())
            .map(|(x, y)| x * y)
            .sum();
        assert_eq!(
            c0,
            commit_to_scalar(c0_scalar, &ck, rands.tl.at(0), x.len())
        );

        //generate Verifier challenge
        let e = ScalarField::from(rand::random::<u64>());
        prover.set_challange(e);

        //answer to Verifier challenge
        let answer = prover.minimal_answer();

        //check arguments
        let ae_ad = a * e + ad;
        let com_fx = commit_to_vector(answer.fx.get_vec(), answer.rx, &ck);
        assert_eq!(ae_ad, com_fx);

        let be_bd = b * e + bd;
        let com_fy = commit_to_vector(answer.fy.get_vec(), answer.sy, &ck);
        assert_eq!(be_bd, com_fy);

        let fxfy: ScalarField = answer
            .fx
            .get_vec()
            .iter()
            .zip(answer.fy.get_vec().iter())
            .map(|(&x, &y)| x * y)
            .sum();
        let fxfy = commit_to_scalar(fxfy, &ck, answer.tz, n);
        let e2 = e * e;
        let cc1c0 = c * e2 + c1 * e + c0;
        assert_eq!(cc1c0, fxfy);
    }
}
