mod commit;
mod prover;
#[cfg(test)]
mod tests {

    use self::commit::*;
    use self::prover::*;
    use super::*;

    #[test]
    fn test_generators() {
        //as this is a mock-up implementation we don't expect large inputs
        let n = 100_000;
        let ck = Generators::new(n);
        println!("(g,h) = ({},{})", ck.g, ck.h);
        let mut temp_v = vec![];
        for i in 1..=n {
            temp_v.push(pow(ck.g, i as u64));
        }
        assert_ne!(ck.g, Fq::from(1));
        assert_ne!(ck.h, Fq::from(1));
        assert!(!temp_v.contains(&ck.h));
    }
}
