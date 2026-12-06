module

public import WebberTwin2.Section2.Progressions

/-!
# Section 2: the converse (Lemma 2.6)

The proof follows the paper: choose the smallest prime factor of a composite
entry of `6k ± 1`, exclude 2 and 3 by residues, determine the cofactor's residue,
and expand the product. The four cases include the paper's omitted `6k - 1`
calculation. No exponent-zero case is discarded in the residue exclusions.
-/

@[expose] public section

namespace Weber

private theorem smallest_factor_ge_five {a : ℕ} (ha : a % 6 = 1 ∨ a % 6 = 5)
    (ha1 : a ≠ 1) : 5 ≤ a.minFac := by
  have hp := Nat.minFac_prime ha1
  have hd := Nat.minFac_dvd a
  have hp4 : a.minFac ≠ 4 := by
    intro h
    rw [h] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  have hcases : a.minFac = 2 ∨ a.minFac = 3 ∨ 5 ≤ a.minFac := by
    have := hp.two_le
    omega
  rcases hcases with h | h | h
  · rw [h] at hd
    rcases hd with ⟨c, hc⟩
    omega
  · rw [h] at hd
    rcases hd with ⟨c, hc⟩
    omega
  · exact h

/-- The factor `p` is the smallest prime divisor, as in the paper's proof. -/
private theorem smallest_factorization {a : ℕ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (hcomp : ¬ Nat.Prime a) (ha : a % 6 = 1 ∨ a % 6 = 5) :
    ∃ p K : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ K ∧ a = p * K := by
  exact ⟨a.minFac, a / a.minFac, Nat.minFac_prime ha1,
    smallest_factor_ge_five ha ha1, Nat.minFac_le_div ha0 hcomp,
    (Nat.mul_div_cancel' (Nat.minFac_dvd a)).symm⟩

private theorem plus_factor_mod_one {k p K : ℕ} (hprod : 6 * k + 1 = p * K)
    (hp : p % 6 = 1) : k = K / 6 * p + nearestSixth p := by
  have hr : 6 * nearestSixth p + 1 = p := by unfold nearestSixth; omega
  have hm : (p % 6 * (K % 6)) % 6 = 1 := by
    rw [← Nat.mul_mod, ← hprod]
    omega
  rw [hp] at hm
  have hK : K = 6 * (K / 6) + 1 := by omega
  rw [hK] at hprod
  nlinarith

private theorem plus_factor_mod_five {k p K : ℕ} (hprod : 6 * k + 1 = p * K)
    (hp : p % 6 = 5) : k = (K + 1) / 6 * p - nearestSixth p := by
  have hr : 6 * nearestSixth p = p + 1 := by unfold nearestSixth; omega
  have hm : (p % 6 * (K % 6)) % 6 = 1 := by
    rw [← Nat.mul_mod, ← hprod]
    omega
  rw [hp] at hm
  have hK : K + 1 = 6 * ((K + 1) / 6) := by omega
  have heq : k + nearestSixth p = (K + 1) / 6 * p := by nlinarith
  omega

private theorem minus_factor_mod_one {k p K : ℕ} (hk : 0 < k)
    (hprod : 6 * k - 1 = p * K) (hp : p % 6 = 1) :
    k = (K + 1) / 6 * p - nearestSixth p := by
  have hr : 6 * nearestSixth p + 1 = p := by unfold nearestSixth; omega
  have he : 6 * k = p * K + 1 := by omega
  have hm : (p % 6 * (K % 6)) % 6 = 5 := by
    rw [← Nat.mul_mod, ← hprod]
    omega
  rw [hp] at hm
  have hK : K + 1 = 6 * ((K + 1) / 6) := by omega
  have heq : k + nearestSixth p = (K + 1) / 6 * p := by nlinarith [he]
  omega

private theorem minus_factor_mod_five {k p K : ℕ} (hk : 0 < k)
    (hprod : 6 * k - 1 = p * K) (hp : p % 6 = 5) :
    k = K / 6 * p + nearestSixth p := by
  have hr : 6 * nearestSixth p = p + 1 := by unfold nearestSixth; omega
  have he : 6 * k = p * K + 1 := by omega
  have hm : (p % 6 * (K % 6)) % 6 = 5 := by
    rw [← Nat.mul_mod, ← hprod]
    omega
  rw [hp] at hm
  have hK : K = 6 * (K / 6) + 1 := by omega
  rw [hK] at he
  nlinarith [he]

/-- The proof of Lemma 2.6 in fact produces a positive index: the cofactor of
the least prime divisor of a composite is at least that divisor. -/
theorem lemma_2_6_positive {k : ℕ} (hk : nonRank k) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧
      ∃ κ : ℕ, 0 < κ ∧ (k = nonRankPlus κ p ∨ k = nonRankMinus κ p) := by
  by_cases hplus : Nat.Prime (6 * k + 1)
  · have hminus : ¬ Nat.Prime (6 * k - 1) := fun hm => hk.2 ⟨hm, hplus⟩
    obtain ⟨p, K, hp, hp5, hK, hprod⟩ := smallest_factorization
      (a := 6 * k - 1) (by have := hk.1; omega) (by have := hk.1; omega)
      hminus (Or.inr (by have := hk.1; omega))
    refine ⟨p, hp, hp5, ?_⟩
    rcases prime_mod_six hp hp5 with h | h
    · exact ⟨(K + 1) / 6, by omega, Or.inr (minus_factor_mod_one hk.1 hprod h)⟩
    · have hm : (p % 6 * (K % 6)) % 6 = 5 := by
        rw [← Nat.mul_mod, ← hprod]
        have := hk.1
        omega
      rw [h] at hm
      exact ⟨K / 6, by omega, Or.inl (minus_factor_mod_five hk.1 hprod h)⟩
  · obtain ⟨p, K, hp, hp5, hK, hprod⟩ := smallest_factorization
      (a := 6 * k + 1) (by omega) (by have := hk.1; omega)
      hplus (Or.inl (by omega))
    refine ⟨p, hp, hp5, ?_⟩
    rcases prime_mod_six hp hp5 with h | h
    · have hm : (p % 6 * (K % 6)) % 6 = 1 := by
        rw [← Nat.mul_mod, ← hprod]
        omega
      rw [h] at hm
      exact ⟨K / 6, by omega, Or.inl (plus_factor_mod_one hprod h)⟩
    · exact ⟨(K + 1) / 6, by omega, Or.inr (plus_factor_mod_five hprod h)⟩

/-- Lemma 2.6 as stated: the nonnegative integer `κ` is a natural number. -/
theorem lemma_2_6 {k : ℕ} (hk : nonRank k) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧
      ∃ κ : ℕ, k = nonRankPlus κ p ∨ k = nonRankMinus κ p := by
  obtain ⟨p, hp, hp5, κ, _, hκ⟩ := lemma_2_6_positive hk
  exact ⟨p, hp, hp5, κ, hκ⟩

/-- Lemma 2.6 with the paper's signed integer arithmetic and real definition of `N`.
The positive witness bound proves that the natural representation did not truncate. -/
theorem lemma_2_6_integer {k : ℕ} (hk : nonRank k) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ ∃ κ : ℕ,
      (k : ℤ) = (κ : ℤ) * p + nearestInteger ((p : ℝ) / 6) ∨
      (k : ℤ) = (κ : ℤ) * p - nearestInteger ((p : ℝ) / 6) := by
  obtain ⟨p, hp, hp5, κ, hκpos, hκ⟩ := lemma_2_6_positive hk
  refine ⟨p, hp, hp5, κ, ?_⟩
  rw [nearestInteger_sixth]
  rcases hκ with h | h
  · left
    rw [h, nonRankPlus_int]
  · right
    rw [h, nonRankMinus_int hκpos hp5]

/-- The zero-exponent branch absent from the proof's power case split.
This refutes that intermediate residue inference, not Lemma 2.6. -/
theorem exponent_zero_counterexample :
    6 * 4 + 1 = (2 : ℕ) ^ 0 * 3 ^ 0 * 5 ^ 2 ∧
    (25 : ℕ) % 6 = 1 ∧ (25 : ℕ) % 6 ≠ 2 ∧ (25 : ℕ) % 6 ≠ 4 := by decide

end Weber
