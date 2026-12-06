module

public import WebberTwin2.Section1
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# Section 2: nearest integers (Definition 2.1 and Lemma 2.2)

`nearestInteger` uses Mathlib's tie convention at half integers. The paper leaves
that convention unspecified; its prime arguments never encounter a tie.
`nearestSixth` is an executable natural-number representation of `N(p/6)`, with
the bridge to the real-valued definition proved below.
-/

@[expose] public section

namespace Weber

/-- Definition 2.1: an integer nearest to a real number. -/
noncomputable def nearestInteger (x : ℝ) : ℤ := round x

theorem nearestInteger_minimal (x : ℝ) (z : ℤ) :
    |x - (nearestInteger x : ℝ)| ≤ |x - (z : ℝ)| :=
  round_le x z

/-- Executable representation of `N(p/6)` for natural `p`. -/
def nearestSixth (p : ℕ) : ℕ := (p + 3) / 6

theorem nearestInteger_sixth (p : ℕ) :
    nearestInteger ((p : ℝ) / 6) = (nearestSixth p : ℤ) := by
  apply round_eq_iff.mpr
  have hlo : 6 * nearestSixth p ≤ p + 3 := by
    unfold nearestSixth
    omega
  have hhi : p + 3 < 6 * nearestSixth p + 6 := by
    unfold nearestSixth
    omega
  have hlo' : (6 : ℝ) * nearestSixth p ≤ p + 3 := by exact_mod_cast hlo
  have hhi' : (p : ℝ) + 3 < 6 * nearestSixth p + 6 := by exact_mod_cast hhi
  constructor <;> push_cast <;> linarith

/-- The elementary residue fact used in the introduction and Lemma 2.2. -/
theorem prime_mod_six {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := hp.eq_one_or_self_of_dvd 2 h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := hp.eq_one_or_self_of_dvd 3 h
    omega
  have hm2 : p % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have hm3 : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Lemma 2.2, the `p ≡ 1 [MOD 6]` branch. -/
theorem nearestSixth_of_mod_one (p : ℕ) (h : p % 6 = 1) :
    nearestSixth p = (p - 1) / 6 := by
  unfold nearestSixth
  omega

/-- Lemma 2.2, the `p ≡ -1 [MOD 6]` branch. -/
theorem nearestSixth_of_mod_five (p : ℕ) (h : p % 6 = 5) :
    nearestSixth p = (p + 1) / 6 := by
  unfold nearestSixth
  omega

/-- Lemma 2.2, retaining both prime hypotheses and both conclusions. -/
theorem lemma_2_2 {p : ℕ} (_hp : Nat.Prime p) (_hp5 : 5 ≤ p) :
    (p % 6 = 1 → nearestSixth p = (p - 1) / 6) ∧
    (p % 6 = 5 → nearestSixth p = (p + 1) / 6) :=
  ⟨nearestSixth_of_mod_one p, nearestSixth_of_mod_five p⟩

/-- Equation (1), expressed using the real nearest-integer definition. -/
theorem lemma_2_2_real {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (p % 6 = 1 → nearestInteger ((p : ℝ) / 6) = (((p - 1) / 6 : ℕ) : ℤ)) ∧
    (p % 6 = 5 → nearestInteger ((p : ℝ) / 6) = (((p + 1) / 6 : ℕ) : ℤ)) := by
  constructor
  · intro h
    rw [nearestInteger_sixth, (lemma_2_2 hp hp5).1 h]
  · intro h
    rw [nearestInteger_sixth, (lemma_2_2 hp hp5).2 h]

/-- Lemma 2.2 in a division-free form for the later arithmetic progressions. -/
theorem nearestSixth_spec {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    6 * nearestSixth p + 1 = p ∨ 6 * nearestSixth p = p + 1 := by
  rcases prime_mod_six hp hp5 with h | h
  · left
    unfold nearestSixth
    omega
  · right
    unfold nearestSixth
    omega

/-- At the prime arguments used by the paper, the distance is strictly below a half. -/
theorem prime_sixth_distance {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    |(p : ℝ) / 6 - (nearestInteger ((p : ℝ) / 6) : ℝ)| = 1 / 6 := by
  rw [nearestInteger_sixth]
  push_cast
  rcases nearestSixth_spec hp hp5 with h | h
  · have h' : (6 : ℝ) * nearestSixth p + 1 = p := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h' : (6 : ℝ) * nearestSixth p = p + 1 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

end Weber
