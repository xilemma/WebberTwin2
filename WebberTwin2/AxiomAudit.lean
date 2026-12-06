module

import WebberTwin2.Section1
import WebberTwin2.Section2

/-!
# Axiom audit of all public proved mathematical declarations

`#print axioms` traverses proof dependencies, including the private helpers of
Lemma 2.6. Expected axioms are a subset of `propext`, `Classical.choice`, and
`Quot.sound`; no declaration should depend on `sorryAx` or a new axiom.
-/

#print axioms Weber.rank_or_nonRank
#print axioms Weber.not_rank_and_nonRank
#print axioms Weber.example1_twinRanks
#print axioms Weber.example1_twinIndices
#print axioms Weber.example1_nonRanks

#print axioms Weber.nearestInteger_minimal
#print axioms Weber.nearestInteger_sixth
#print axioms Weber.prime_mod_six
#print axioms Weber.nearestSixth_of_mod_one
#print axioms Weber.nearestSixth_of_mod_five
#print axioms Weber.lemma_2_2
#print axioms Weber.lemma_2_2_real
#print axioms Weber.nearestSixth_spec
#print axioms Weber.prime_sixth_distance

#print axioms Weber.corollary_2_3_first
#print axioms Weber.corollary_2_3_second_with_prime
#print axioms Weber.corollary_2_3_literal_counterexample
#print axioms Weber.corollary_2_3_second_literal_refuted
#print axioms Weber.example2_first_twinRanks
#print axioms Weber.example2_second_twinRanks
#print axioms Weber.example2_not_twinRanks

#print axioms Weber.lemma_2_5_a_plus
#print axioms Weber.lemma_2_5_b_plus
#print axioms Weber.lemma_2_5_a_minus
#print axioms Weber.lemma_2_5_b_minus
#print axioms Weber.nonRankPlus_pos
#print axioms Weber.nonRankMinus_pos
#print axioms Weber.nonRankPlus_int
#print axioms Weber.nonRankMinus_int
#print axioms Weber.lemma_2_5_plus
#print axioms Weber.lemma_2_5_minus
#print axioms Weber.lemma_2_5
#print axioms Weber.nonRank_symmetry
#print axioms Weber.nonRankPlus_mod
#print axioms Weber.nonRankMinus_mod
#print axioms Weber.two_progression_residues
#print axioms Weber.lemma_2_5_count
#print axioms Weber.larger_prime_counterexample
#print axioms Weber.larger_prime_claim_refuted
#print axioms Weber.finite_sieve_survivor_counterexample

#print axioms Weber.lemma_2_6_positive
#print axioms Weber.lemma_2_6
#print axioms Weber.lemma_2_6_integer
#print axioms Weber.exponent_zero_counterexample
