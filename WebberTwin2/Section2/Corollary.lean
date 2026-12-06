module

public import WebberTwin2.Section2.Nearest

/-!
# Section 2: Corollary 2.3 and Example 2

The second sentence of Corollary 2.3 does not explicitly repeat that `p` is
prime. We retain that literal statement as `Corollary23SecondLiteral` and refute
it at `p = 35`. Its contextual interpretation, with primality explicitly
assumed, is proved separately. Neither interpretation silently replaces the
other.
-/

@[expose] public section

namespace Weber

/-- Corollary 2.3, first sentence, by substitution in Definition 1.1. -/
theorem corollary_2_3_first {p : ℕ} (hp : Nat.Prime p) (hmod : p % 6 = 1)
    (hprev : Nat.Prime (p - 2)) : twinRank ((p - 1) / 6) := by
  have hp2 := hp.two_le
  have hleft : 6 * ((p - 1) / 6) - 1 = p - 2 := by omega
  have hright : 6 * ((p - 1) / 6) + 1 = p := by omega
  refine ⟨by omega, ?_, ?_⟩
  · simpa only [hleft] using hprev
  · simpa only [hright] using hp

/-- Corollary 2.3, second sentence under the explicitly stated contextual
interpretation that `p` is still required to be prime. -/
theorem corollary_2_3_second_with_prime {p : ℕ} (hp : Nat.Prime p)
    (hmod : p % 6 = 5) (hnext : Nat.Prime (p + 2)) : twinRank ((p + 1) / 6) := by
  have hleft : 6 * ((p + 1) / 6) - 1 = p := by omega
  have hright : 6 * ((p + 1) / 6) + 1 = p + 2 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · simpa only [hleft] using hp
  · simpa only [hright] using hnext

/-- The literal second sentence of Corollary 2.3, with no primality assumption
on `p`. This proposition is false. -/
def Corollary23SecondLiteral : Prop :=
  ∀ p : ℕ, p % 6 = 5 → Nat.Prime (p + 2) → twinRank ((p + 1) / 6)

/-- A kernel-checked witness against that literal reading: `p = 35`. -/
theorem corollary_2_3_literal_counterexample :
    35 % 6 = 5 ∧ Nat.Prime (35 + 2) ∧ nonRank ((35 + 1) / 6) := by decide

/-- The literal reading of the second sentence of Corollary 2.3 is refuted. -/
theorem corollary_2_3_second_literal_refuted : ¬ Corollary23SecondLiteral := by
  intro h
  exact (by decide : ¬ twinRank 6) (h 35 (by decide) (by decide))

/-- Example 2: the explicitly listed primes congruent to `1` modulo `6`. -/
theorem example2_first_twinRanks :
    ∀ p ∈ ([7, 13, 19, 31, 43, 61, 73] : List ℕ), twinRank (nearestSixth p) := by
  decide

/-- Example 2: the explicitly listed primes congruent to `-1` modulo `6`. -/
theorem example2_second_twinRanks :
    ∀ p ∈ ([5, 11, 17, 29, 41, 59, 71] : List ℕ), twinRank (nearestSixth p) := by
  decide

/-- Example 2: none of the remaining explicitly listed primes gives a twin rank. -/
theorem example2_not_twinRanks :
    ∀ p ∈ ([23, 37, 47, 53, 67] : List ℕ), ¬ twinRank (nearestSixth p) := by decide

end Weber
