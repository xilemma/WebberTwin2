# Verification report: Sections 1–2

Checked 2026-12-06 against the supplied [adhjwarx.tex](adhjwarx.tex), identified by
the user as arXiv:1203.5240v7. The source is unchanged. Sections 3–6 are outside
this increment and have not been assessed.

**Verified** means the displayed Lean statement has a kernel-checked proof.
**Refuted** means its negation or an explicit counterexample is proved.
**Ambiguous** marks a missing convention or more than one reasonable reading.
**Unresolved** would mean an unfinished proof, not mathematical invalidity.
There are no unfinished Lean obligations in this increment; the source's proof
gaps and ambiguous statements remain findings, not silently amended results.

All names below are in namespace `Weber`.

| Paper result / source lines | Status | Lean declaration / evidence |
| --- | --- | --- |
| Definition 1.1 (54–58) | Verified translation | `twinRank`, `twinIndex`, `nonRank` in [Section1.lean](WebberTwin2/Section1.lean) |
| Introduction: primes ≥ 5 have form 6m ± 1 (44–46) | Verified | `prime_mod_six` in [Nearest.lean](WebberTwin2/Section2/Nearest.lean) |
| Example 1 (62–65) | Verified | `example1_twinRanks`, `example1_twinIndices`, `example1_nonRanks`; every explicitly listed entry |
| Positive integers partition into twin- and non-ranks (67–71) | Verified | `rank_or_nonRank`, `not_rank_and_nonRank` |
| Definition 2.1 (83–85) | Verified away from ties; ambiguous at ties | `nearestInteger`, `nearestInteger_minimal`; `prime_sixth_distance` excludes ties at the prime arguments |
| Lemma 2.2 / Eq. (1) (87–94) | Verified | `lemma_2_2`, `lemma_2_2_real`, `nearestSixth_spec` |
| Corollary 2.3, first sentence (96–98) | Verified | `corollary_2_3_first` in [Corollary.lean](WebberTwin2/Section2/Corollary.lean) |
| Corollary 2.3, second sentence (98–100) | Ambiguous; literal reading refuted | `Corollary23SecondLiteral`, `corollary_2_3_second_literal_refuted`; conditional contextual reading: `corollary_2_3_second_with_prime` |
| Example 2 (103–105) | Verified | `example2_first_twinRanks`, `example2_second_twinRanks`, `example2_not_twinRanks` |
| Lemma 2.5, positivity and non-ranks (107–113) | Verified | `lemma_2_5`, `nonRankPlus_pos`, `nonRankMinus_pos` in [Progressions.lean](WebberTwin2/Section2/Progressions.lean) |
| Lemma 2.5(a),(b), sandwich pairs (115–147) | Verified | `lemma_2_5_a_plus`, `lemma_2_5_a_minus`, `lemma_2_5_b_plus`, `lemma_2_5_b_minus` |
| Two progressions and symmetry (112–113, 148–151) | Verified | `nonRankPlus_mod`, `nonRankMinus_mod`, `two_progression_residues`, `nonRank_symmetry` |
| Notation 2 = 2^ν(p) (112) | Ambiguous notation; conventional interpretation verified | `nu := Nat.primeFactors.card`, `lemma_2_5_count`; the supplied source never explicitly defines ν |
| Lemma 2.6 (172–174) | Verified statement; written proof gap below | `lemma_2_6`, `lemma_2_6_integer` in [Converse.lean](WebberTwin2/Section2/Converse.lean) |
| No non-rank generated at p can also be found at a larger prime (201–204) | Refuted | `larger_prime_counterexample`, `larger_prime_claim_refuted` |
| Passing smaller primes permanently certifies a twin rank (205–208) | Ambiguous; sieve-survivor interpretation refuted | `finite_sieve_survivor_counterexample`; the source gives no finite certification condition here |

The source has no result numbered 2.4. Historical claims, cited external results
(including Chen's theorem), and informal parity-defect assertions are background,
not formalized results of this increment.

## Mathematical findings

1. **Corollary 2.3:** the second sentence omits that `p` is prime. Literally,
   `p = 35 ≡ -1 (mod 6)` and `p + 2 = 37` is prime, but `(p + 1)/6 = 6`
   is a non-rank: its pair is `(35, 37)`. Both this counterexample and the
   negation of the literal universal statement are checked. A separate theorem
   proves the contextual reading with `Nat.Prime p` explicitly assumed; it is
   not presented as a proof of the literal wording.

2. **Lemma 2.6's proof (175–182):** the discussion of powers of 2, 3 and 5
   omits exponent-zero branches. In particular, the displayed residue argument
   for `2^λ 5^ν` presupposes `λ > 0`. The permitted case
   `6·4 + 1 = 2^0 3^0 5^2 = 25 ≡ 1 (mod 6)` has neither residue 2 nor 4.
   `exponent_zero_counterexample` verifies these facts. This is a gap in that
   explanatory case split, not a counterexample to Lemma 2.6.

   The Lean proof verifies the stated conclusion using the author's main
   strategy: choose the **smallest** prime divisor of the composite entry,
   exclude divisors 2 and 3 by congruences, determine both factor residues,
   and expand the product. It spells out the `6k - 1` cases that the paper calls
   similar. Direct divisibility exclusions supply the missing modular details;
   the flawed exponent paragraph itself is **not** certified as a valid proof.
   Thus statement verification does not certify every sentence of the printed
   proof. No conclusion or hypothesis of Lemma 2.6 is changed.

3. **Closing paragraph:** `11 = 2·5 + N(5/6) = 1·13 - N(13/6)` is generated
   by primes 5 and 13. Its pair is `(65, 67)`, with `65 = 5·13`.
   This refutes the assertion about the absence of larger generating primes.
   Separately, rank candidate 8 survives both progressions for prime 5, but
   `8 = 1·7 + N(7/6)` is removed at prime 7 (`6·8 + 1 = 49`).
   Survival of an initial sieve stage therefore does not certify primality.
   An already proved twin rank cannot be a non-rank, by Definition 1.1 and
   Lemma 2.5; the ambiguity is the claimed finite certification.

## Representation and proof trace

Ranks and primes use `ℕ`, with positivity included in Definition 1.1. The twin
pair `(3, 5)` is outside the author's `6m ± 1` definition. `nearestInteger : ℝ → ℤ`
uses Mathlib's nearest integer, breaking half-integer ties upwards; the author
leaves ties unspecified. The checked distance at prime arguments is exactly
`1/6`, so this convention cannot affect the results here.

`nearestSixth p := (p + 3)/6` is an executable representation, connected to the
real definition by `nearestInteger_sixth`. Lemma 2.2 follows by substitution of
the two residues, and Corollary 2.3 by substitution in Definition 1.1. Lemma 2.5
uses the author's explicit sandwich pairs and composite multiples, not a
different sieve argument.

Natural subtraction truncates at zero. The plus/minus functions are used at
positive indices for Lemma 2.5; `nonRankPlus_int` and `nonRankMinus_int` prove
agreement with signed arithmetic there. `lemma_2_6_positive` records a positive
witness obtained in the least-factor proof, and `lemma_2_6_integer` gives the
paper's nonnegative-index conclusion directly in `ℤ` using `nearestInteger`.
No negative zero-index term is asserted to be a natural non-rank.

Equation trace: (1) `lemma_2_2_real`; (2) `nonRankPlus`/`nonRankMinus`;
(3)–(6) the two `lemma_2_5_a_*` pair identities; (7)–(9) the two
`lemma_2_5_b_*` identities. The center equations follow by adding/subtracting 1
from those pairs. Expansions (10)–(11) occur in the private `plus_factor_mod_one`
and `plus_factor_mod_five` proofs in `Converse.lean`; the two analogous minus
cases are also present. Ellipses in examples are not interpreted as additional
claims.

## Build and trust audit

Lean `4.37.0-rc2`; Mathlib revision
`0c200c9b54fe785fbaeea52be8f47c60245788bc`, as pinned in the existing manifest.
The project was compiled incrementally through Section 1, nearest integers,
Corollary 2.3, progressions and the converse, then with `lake build`.

[AxiomAudit.lean](WebberTwin2/AxiomAudit.lean) runs `#print axioms` for all 44
public proved mathematical declarations, traversing private proof dependencies.
The audit permits only Lean/Mathlib's standard `propext`, `Classical.choice`
and `Quot.sound`. There are **no new axioms, no `sorry`, and no `sorryAx`
dependencies**. Explicit finite examples and counterexamples use kernel-checked
`decide`, not `native_decide`.

`lake build`, the 44-entry axiom audit and `Examples.lean` all completed
successfully. The examples reproduce both lists in Example 1 and the larger-prime
overlap `(11, 11)`, among other outputs.

Reproduce the audit and runnable examples with the commands in
[README.md](README.md). The checked audit output is saved in
[verification/axioms.txt](verification/axioms.txt).
