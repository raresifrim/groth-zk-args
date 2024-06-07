mod commit;
mod prover;
#[cfg(test)]
mod tests {

    use ark_std::iterable::Iterable;

    use self::commit::*;
    use self::prover::*;
    use super::*;

    fn commit_to_vector(v: &[Fq], r: Fq, ck: &Generators) -> G {
        let mut c = Generators::pow(ck.h, ((r.0).0)[0]);
        for (i, &x) in v.iter().enumerate() {
            let gi = Generators::pow(ck.g, i as u64 + 1);
            c *= Generators::pow(gi, ((x.0).0)[0]);
        }
        c
    }

    fn commit_to_raw_vector(v: &[u64], r: u64, ck: &Generators) -> G {
        let mut c = Generators::pow(ck.h, r);
        for (i, &x) in v.iter().enumerate() {
            let gi = Generators::pow(ck.g, i as u64 + 1);
            c *= Generators::pow(gi, x);
        }
        c
    }

    fn commit_to_raw_scalar(z: u64, ck: &Generators, r: u64, n: usize) -> G {
        let mut c = Generators::pow(ck.h, r);
        for i in 1..=n {
            let gi = Generators::pow(ck.g, i as u64);
            c *= Generators::pow(gi, z);
        }
        c
    }

    #[test]
    fn test_generators() {
        //as this is a mock-up implementation we don't expect large inputs
        let n = 100;
        let ck = Generators::new(n);
        println!("(g,h) = ({},{})", ck.g, ck.h);
        let mut temp_v = vec![];
        for i in 1..=n {
            temp_v.push(Generators::pow(ck.g, i as u64));
        }

        assert_ne!(ck.g, G::from(1));
        assert_ne!(ck.h, G::from(1));
        assert!(!temp_v.contains(&ck.h));

        //randomizers are from Mersenne31 field
        let r = rand::random::<u32>();
        let e = rand::random::<u32>();
        let er: u64 = e as u64 * r as u64;
        assert_eq!(
            Generators::pow(ck.g, er),
            Generators::pow(Generators::pow(ck.g, r as u64), e as u64)
        );
        let r = Fq::from(r);
        let e = Fq::from(e);
        let er = Fq::from(er);
        assert_eq!(
            Generators::pow(ck.g, (er.0).0[0]),
            Generators::pow(ck.g, ((r * e).0).0[0])
        );
    }

    #[test]
    fn test_minimal_case() {
        //test for vectors of 100 elements each
        let n = 10;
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
        let x: Vec<Fq> = x.iter().map(|x| Fq::from(*x)).collect();
        let y: Vec<Fq> = y.iter().map(|x| Fq::from(*x)).collect();
        //check if z is computed correctly
        //compute z
        let z: Fq = x.iter().zip(y.iter()).map(|(x, y)| x * y).sum();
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
        let c1_scalar: Fq = x
            .iter()
            .zip(rands.dy.get_vec().iter())
            .map(|(x, y)| x * y)
            .sum();
        let c1_scalar: Fq = c1_scalar
            + rands
                .dx
                .get_vec()
                .iter()
                .zip(y.iter())
                .map(|(x, y)| x * y)
                .sum::<Fq>();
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
        let e = Fq::from(rand::random::<u64>());
        prover.set_challange(e);

        //answer to Verifier challenge
        let answer = prover.minimal_answer();

        //check arguments
        //com(fx;rx) = com(ex;er) * com(dx;rd) as per Pedersen commitment property
        //a^e = com(ex;er) = com(x;r)^e
        //a^e * ad = com(ex;er) * com(dx;rd)
        let ex: Vec<u64> = x.iter().map(|&x| x.0 .0[0] * e.0 .0[0]).collect();
        let er = r.0 .0[0] * e.0 .0[0];
        let ae = Generators::pow(a, ((e.0).0)[0]);
        let ae_ad = ae * ad;
        assert_eq!(ae, commit_to_raw_vector(&ex, er, &ck));
        assert_eq!(
            ae * ad,
            commit_to_raw_vector(&ex, er, &ck) * rands.dx.commit(&ck, rands.rd)
        );
        let com_fx = commit_to_raw_vector(&answer.fx, answer.rx, &ck);
        assert_eq!(ae_ad, com_fx);

        //skip extra checks for these arguments and check final equality directly
        //if this equality checks than all other extra checks are also true
        let be_bd = Generators::pow(b, ((e.0).0)[0]) * bd;
        let com_fy = commit_to_raw_vector(&answer.fy, answer.sy, &ck);
        assert_eq!(be_bd, com_fy);

        //TODO: check why this argument is failing
        let fxfy: u64 = answer
            .fx
            .iter()
            .zip(answer.fy.iter())
            .map(|(&x, &y)| x * y)
            .sum();
        let fxfy = commit_to_raw_scalar(fxfy, &ck, answer.tz, n);
        let e2 = e.0 .0[0] * e.0 .0[0];
        let cc1c0 = Generators::pow(c, e2) * Generators::pow(c1, ((e.0).0)[0]) * c0;
        assert_eq!(cc1c0, fxfy);
    }
}
