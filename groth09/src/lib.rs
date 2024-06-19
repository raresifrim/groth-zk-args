mod commit;
mod prover;
#[cfg(test)]
mod tests {

    use std::u64;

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
            Commitment::Recursive(_) => panic!("Expected to receive a Short Commitment here!"),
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
        let m = 16;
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
            Commitment::Recursive(_) => panic!("Expected to receive a Long Commitment here!"),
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
            Commitment::Recursive(_) => panic!("Expected to receive a Short Commitment here!"),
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

    #[test]
    fn test_recursive_case() {
        let n = 100;
        let mut m = 16; //must be power of two
        let ck = Generators::new(n);

        let mut x = vec![];
        let mut y = vec![];
        for _ in 0..m {
            for _ in 0..n {
                x.push(rand::random::<u64>());
                y.push(rand::random::<u64>());
            }
        }

        let mut prover = Prover::new(&x, &y, m);
        let mut next_commitment;
        loop {
            println!("Current round:{m}");
            if m > 1 {
                let (current_r, current_s, current_t) = prover.get_rst();
                let (current_r, current_s) = (current_r.clone(), current_s.clone());
                let tl = prover.generate_recursive_randoms().clone();
                //copy commitment of current round prover configuration
                let current_commitment = match prover.recursive_round_commit(&ck) {
                    Commitment::Short(_) => panic!("Expected to receive a Long Commitment here!"),
                    Commitment::Recursive(_) => {
                        panic!("Expected to receive a Long Commitment here!")
                    }
                    Commitment::Long(x) => x,
                };
                //clone current inputs for comparison with next values
                let x = prover.x.clone();
                let y = prover.y.clone();
                let z = prover.z;
                //generate challenge from Verifier
                let e = ScalarField::from(rand::random::<u64>());
                prover.set_challange(e);
                //generate next prover based on given challenge
                //also generate next commitments of new prover
                (prover, next_commitment) = prover.recursive_round_answer(&ck);
                //unwrap commitment
                let next_commitment = match next_commitment {
                    Commitment::Recursive(x) => x,
                    Commitment::Long(_) => panic!("Expected to receive a Short Commitment here!"),
                    Commitment::Short(_) => {
                        panic!("Expected to receive a Recursive Commitment here!")
                    }
                };
                let (next_r, next_s, next_t) = prover.get_rst();

                //check the equalities between new and old commitments
                //and between new and old provers
                for i in 1..=(m / 2) {
                    assert_eq!(
                        next_commitment.a[i - 1],
                        current_commitment.a[2 * i - 2] + current_commitment.a[2 * i - 1] * e
                    );
                    assert_eq!(
                        next_commitment.b[i - 1],
                        current_commitment.b[2 * i - 2] * e + current_commitment.b[2 * i - 1]
                    );

                    assert_eq!(
                        prover.x[i - 1],
                        x[2 * i - 2].sum(&x[2 * i - 1].scalar_product(e))
                    );
                    assert_eq!(
                        prover.y[i - 1],
                        y[2 * i - 2].scalar_product(e).sum(&y[2 * i - 1])
                    );
                    assert_eq!(
                        next_r.at(i - 1),
                        current_r.at(2 * i - 2) + current_r.at(2 * i - 1) * e
                    );
                    assert_eq!(
                        next_s.at(i - 1),
                        current_s.at(2 * i - 2) * e + current_s.at(2 * i - 1)
                    );
                }
                assert_eq!(
                    next_commitment.c,
                    current_commitment.cl[0] * e * e
                        + current_commitment.c * e
                        + current_commitment.cl[1]
                );
                assert_eq!(next_t, tl.at(0) * e * e + current_t * e + tl.at(1));
                assert_eq!(
                    prover.z,
                    e * e
                        * (1..=m / 2)
                            .map(|i| x[2 * i - 1].dot_product(&y[2 * i - 2]))
                            .sum::<ScalarField>()
                        + e * z
                        + (1..=m / 2)
                            .map(|i| x[2 * i - 2].dot_product(&y[2 * i - 1]))
                            .sum::<ScalarField>()
                );
                //if everything checks we can move to next round
            } else {
                //from here we run the same steps and asserts as in the minimal case
                assert_eq!(prover.x.len(), 1);
                assert_eq!(prover.y.len(), 1);

                let commitments = match prover.recursive_round_commit(&ck) {
                    Commitment::Short(x) => x,
                    Commitment::Long(_) => panic!("Expected to receive a Short Commitment here!"),
                    Commitment::Recursive(_) => {
                        panic!("Expected to receive a Short Commitment here!")
                    }
                };
                let (r, s, t) = prover.get_rst();
                let r = r.at(0);
                let s = s.at(0);
                let a = commit_to_vector(prover.x[0].get_vec(), r, &ck);
                let b = commit_to_vector(prover.y[0].get_vec(), s, &ck);
                let c = commit_to_scalar(prover.z, &ck, t, n);
                assert_eq!(a, commitments.a);
                assert_eq!(b, commitments.b);
                assert_eq!(c, commitments.c);

                //generate randomizers and commit to them
                let rands = prover.generate_randoms().clone();
                let (ad, bd, c1, c0) = prover.commit_to_randoms(&ck);
                assert_eq!(ad, commit_to_vector(rands.dx.get_vec(), rands.rd, &ck));
                assert_eq!(bd, commit_to_vector(rands.dy.get_vec(), rands.sd, &ck));
                let c1_scalar: ScalarField = prover.x[0]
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
                        .zip(prover.y[0].get_vec().iter())
                        .map(|(x, y)| x * y)
                        .sum::<ScalarField>();
                assert_eq!(
                    c1,
                    commit_to_scalar(c1_scalar, &ck, rands.tl.at(1), prover.x[0].len())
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
                    commit_to_scalar(c0_scalar, &ck, rands.tl.at(0), prover.x[0].len())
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
                let ex: Vec<ScalarField> = prover.x[0].get_vec().iter().map(|&x| x * e).collect();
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

                //last round -> we can exit loop
                break;
            }
            m /= 2;
        }
    }
}
