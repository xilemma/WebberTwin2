module

public import WebberTwin2.Section2.Nearest
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin

/-!
# Section 2: the two non-rank progressions (Lemma 2.5)

The four pair identities preserve the author's proof: one entry is a product
of two numbers greater than one. Natural subtraction agrees with integer
subtraction under the stated positive-index hypotheses, as the bounds below show.
The final paragraph's claim about larger primes is recorded and refuted explicitly.
-/

@[expose] public section

namespace Weber

/-- Lemma 2.5, the plus progression `k(n,p)⁺`. -/
def nonRankPlus (n p : ℕ) : ℕ := n * p + nearestSixth p

/-- Lemma 2.5, the minus progression `k(n,p)⁻`; used at positive indices. -/
def nonRankMinus (n p : ℕ) : ℕ := n * p - nearestSixth p

/-- Lemma 2.5(a): the plus index is sandwiched by `((6n+1)p-2, (6n+1)p)`. -/
lemma lemma_2_5_a_plus (n p : ℕ) (hmod : p % 6 = 1) :
    (6 * nonRankPlus n p - 1, 6 * nonRankPlus n p + 1) =
      ((6 * n + 1) * p - 2, (6 * n + 1) * p) := by
  have hround : 6 * nearestSixth p + 1 = p := by
    unfold nearestSixth
    omega
  unfold nonRankPlus
  have hr : 6 * (n * p + nearestSixth p) + 1 = (6 * n + 1) * p := by
    nlinarith
  apply Prod.ext <;> dsimp <;> omega

/-- Lemma 2.5(b): the plus index is sandwiched by `((6n+1)p, (6n+1)p+2)`. -/
lemma lemma_2_5_b_plus (n p : ℕ) (hmod : p % 6 = 5) :
    (6 * nonRankPlus n p - 1, 6 * nonRankPlus n p + 1) =
      ((6 * n + 1) * p, (6 * n + 1) * p + 2) := by
  have hround : 6 * nearestSixth p = p + 1 := by
    unfold nearestSixth
    omega
  unfold nonRankPlus
  have hr : 6 * (n * p + nearestSixth p) = (6 * n + 1) * p + 1 := by
    nlinarith
  apply Prod.ext <;> dsimp <;> omega

/-- Lemma 2.5(a): the minus index is sandwiched by `((6n-1)p, (6n-1)p+2)`. -/
lemma lemma_2_5_a_minus (n p : ℕ) (hn : 0 < n) (hmod : p % 6 = 1) :
    (6 * nonRankMinus n p - 1, 6 * nonRankMinus n p + 1) =
      ((6 * n - 1) * p, (6 * n - 1) * p + 2) := by
  have hround : 6 * nearestSixth p + 1 = p := by
    unfold nearestSixth
    omega
  have hnprod : p ≤ n * p := by nlinarith
  have hdist : nearestSixth p ≤ n * p := by omega
  have hsub := Nat.sub_add_cancel hdist
  have hsubn : 6 * n - 1 + 1 = 6 * n := by omega
  unfold nonRankMinus
  have hr : 6 * (n * p - nearestSixth p) = (6 * n - 1) * p + 1 := by
    nlinarith
  apply Prod.ext <;> dsimp <;> omega

/-- Lemma 2.5(b): the minus index is sandwiched by `((6n-1)p-2, (6n-1)p)`. -/
lemma lemma_2_5_b_minus (n p : ℕ) (hn : 0 < n) (hmod : p % 6 = 5) :
    (6 * nonRankMinus n p - 1, 6 * nonRankMinus n p + 1) =
      ((6 * n - 1) * p - 2, (6 * n - 1) * p) := by
  have hround : 6 * nearestSixth p = p + 1 := by
    unfold nearestSixth
    omega
  have hnprod : p ≤ n * p := by nlinarith
  have hdist : nearestSixth p ≤ n * p := by omega
  have hsub := Nat.sub_add_cancel hdist
  have hsubn : 6 * n - 1 + 1 = 6 * n := by omega
  unfold nonRankMinus
  have hr : 6 * (n * p - nearestSixth p) + 1 = (6 * n - 1) * p := by
    nlinarith
  apply Prod.ext <;> dsimp <;> omega

lemma nonRankPlus_pos {n p : ℕ} (hn : 0 < n) (hp5 : 5 ≤ p) :
    0 < nonRankPlus n p := by
  unfold nonRankPlus
  nlinarith

lemma nonRankMinus_pos {n p : ℕ} (hn : 0 < n) (hp5 : 5 ≤ p) :
    0 < nonRankMinus n p := by
  have hbound : nearestSixth p < p := by unfold nearestSixth; omega
  have hnprod : p ≤ n * p := by nlinarith
  unfold nonRankMinus
  omega

/-- The executable plus progression agrees with the paper's integer arithmetic. -/
lemma nonRankPlus_int (n p : ℕ) :
    (nonRankPlus n p : ℤ) = (n : ℤ) * p + nearestSixth p := by
  simp [nonRankPlus]

/-- No truncation occurs in the minus progression at the indices used in Lemma 2.5. -/
lemma nonRankMinus_int {n p : ℕ} (hn : 0 < n) (hp5 : 5 ≤ p) :
    (nonRankMinus n p : ℤ) = (n : ℤ) * p - nearestSixth p := by
  have hbound : nearestSixth p < p := by unfold nearestSixth; omega
  have hnprod : p ≤ n * p := by nlinarith
  have hdist : nearestSixth p ≤ n * p := by omega
  simp only [nonRankMinus, Nat.cast_sub hdist, Nat.cast_mul]

lemma lemma_2_5_plus {n p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hn : 0 < n) : nonRank (nonRankPlus n p) := by
  refine ⟨nonRankPlus_pos hn hp5, ?_⟩
  have hcomp : ¬ Nat.Prime ((6 * n + 1) * p) :=
    Nat.not_prime_mul (by omega) (by omega)
  rcases prime_mod_six hp hp5 with h | h
  · have heq := congrArg Prod.snd (lemma_2_5_a_plus n p h)
    dsimp only at heq
    intro hpr
    exact hcomp (heq ▸ hpr.2)
  · have heq := congrArg Prod.fst (lemma_2_5_b_plus n p h)
    dsimp only at heq
    intro hpr
    exact hcomp (heq ▸ hpr.1)

lemma lemma_2_5_minus {n p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hn : 0 < n) : nonRank (nonRankMinus n p) := by
  refine ⟨nonRankMinus_pos hn hp5, ?_⟩
  have hcomp : ¬ Nat.Prime ((6 * n - 1) * p) :=
    Nat.not_prime_mul (by omega) (by omega)
  rcases prime_mod_six hp hp5 with h | h
  · have heq := congrArg Prod.fst (lemma_2_5_a_minus n p hn h)
    dsimp only at heq
    intro hpr
    exact hcomp (heq ▸ hpr.1)
  · have heq := congrArg Prod.snd (lemma_2_5_b_minus n p hn h)
    dsimp only at heq
    intro hpr
    exact hcomp (heq ▸ hpr.2)

/-- Lemma 2.5: every positive-index term of either progression is a non-rank. -/
lemma lemma_2_5 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∀ n, 0 < n → nonRank (nonRankPlus n p) ∧ nonRank (nonRankMinus n p) := by
  intro n hn
  exact ⟨lemma_2_5_plus hp hp5 hn, lemma_2_5_minus hp hp5 hn⟩

lemma nonRank_symmetry {n p : ℕ} (hn : 0 < n) (hp5 : 5 ≤ p) :
    nonRankPlus n p - n * p = nearestSixth p ∧
      n * p - nonRankMinus n p = nearestSixth p := by
  have hbound : nearestSixth p < p := by unfold nearestSixth; omega
  have hnprod : p ≤ n * p := by nlinarith
  unfold nonRankPlus nonRankMinus
  omega

/-- The plus progression has the single residue `N(p/6)` modulo `p`. -/
lemma nonRankPlus_mod {n p : ℕ} (hp5 : 5 ≤ p) :
    nonRankPlus n p % p = nearestSixth p := by
  have hbound : nearestSixth p < p := by unfold nearestSixth; omega
  simp [nonRankPlus, Nat.add_mod, Nat.mod_eq_of_lt hbound]

/-- The minus progression has the single residue `p - N(p/6)` modulo `p`. -/
lemma nonRankMinus_mod {n p : ℕ} (hn : 0 < n) (hp5 : 5 ≤ p) :
    nonRankMinus n p % p = p - nearestSixth p := by
  have hbound : 0 < nearestSixth p ∧ nearestSixth p < p := by
    unfold nearestSixth
    omega
  have hprod : p ≤ n * p := by nlinarith
  have hsub := Nat.sub_add_cancel (show nearestSixth p ≤ n * p by omega)
  have hsubn : n - 1 + 1 = n := by omega
  have hsubp : p - nearestSixth p + nearestSixth p = p := by omega
  have heq : nonRankMinus n p = (n - 1) * p + (p - nearestSixth p) := by
    unfold nonRankMinus
    nlinarith
  rw [heq]
  have hlt : p - nearestSixth p < p := by omega
  simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]

/-- Lemma 2.5: the displayed progressions occupy two distinct residue classes. -/
lemma two_progression_residues {p : ℕ} (hp5 : 5 ≤ p) :
    ({nearestSixth p, p - nearestSixth p} : Finset ℕ).card = 2 := by
  have hneq : nearestSixth p ≠ p - nearestSixth p := by
    unfold nearestSixth
    omega
  simp [hneq]

/-- Conventional interpretation of the paper's undefined `ν`: the number of
distinct prime divisors. The verification report flags this interpretation. -/
def nu (n : ℕ) : ℕ := n.primeFactors.card

/-- The equality `2 = 2^ν(p)` appearing in Lemma 2.5. -/
lemma lemma_2_5_count {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ({nearestSixth p, p - nearestSixth p} : Finset ℕ).card = 2 ^ nu p := by
  rw [two_progression_residues hp5]
  simp [nu, hp.primeFactors]

/-- Counterexample to Section 2's final paragraph: both primes generate non-rank 11. -/
lemma larger_prime_counterexample :
    Nat.Prime 5 ∧ Nat.Prime 13 ∧ 5 < 13 ∧
      nonRankPlus 2 5 = 11 ∧ nonRankMinus 1 13 = 11 ∧ nonRank 11 := by decide

/-- A plus/minus special case already refutes the asserted absence of larger primes. -/
lemma larger_prime_claim_refuted :
    ¬ (∀ (k p q n m : ℕ), Nat.Prime p → 5 ≤ p → Nat.Prime q → 5 ≤ q →
      0 < n → 0 < m → k = nonRankPlus n p → k = nonRankMinus m q → q ≤ p) := by
  intro h
  have hf := h 11 5 13 2 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  omega

/-- A survivor of the `p = 5` step can be removed by the next prime `p = 7`. -/
lemma finite_sieve_survivor_counterexample :
    (∀ n : ℕ, 0 < n → nonRankPlus n 5 ≠ 8 ∧ nonRankMinus n 5 ≠ 8) ∧
      nonRankPlus 1 7 = 8 ∧ nonRank 8 := by
  refine ⟨?_, by decide, by decide⟩
  intro n hn
  norm_num [nonRankPlus, nonRankMinus, nearestSixth]
  omega

end Weber

