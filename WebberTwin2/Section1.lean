module

public import Mathlib.Data.Nat.Prime.Defs

/-!
# Section 1: Introduction

Source: `adhjwarx.tex`, Definition 1.1 and Example 1.
The paper's integers are positive: zero is neither a twin rank nor a non-rank.
For positive `m`, the natural-number expression `6 * m - 1` is ordinary subtraction.
-/

@[expose] public section

namespace Weber

/-- Definition 1.1: the rank of an ordinary twin pair `6m ± 1`. -/
def twinRank (m : ℕ) : Prop :=
  0 < m ∧ Nat.Prime (6 * m - 1) ∧ Nat.Prime (6 * m + 1)

/-- Definition 1.1: the twin index corresponding to a rank. -/
def twinIndex (m : ℕ) : ℕ := 6 * m

/-- Definition 1.1: a positive integer whose pair is not both prime. -/
def nonRank (m : ℕ) : Prop :=
  0 < m ∧ ¬ (Nat.Prime (6 * m - 1) ∧ Nat.Prime (6 * m + 1))

instance (m : ℕ) : Decidable (twinRank m) := inferInstanceAs (Decidable (_ ∧ _))
instance (m : ℕ) : Decidable (nonRank m) := inferInstanceAs (Decidable (_ ∧ _))

/-- Section 1, after Example 1: every positive integer is a rank or a non-rank. -/
theorem rank_or_nonRank {m : ℕ} (hm : 0 < m) : twinRank m ∨ nonRank m := by
  by_cases h : Nat.Prime (6 * m - 1) ∧ Nat.Prime (6 * m + 1)
  · exact Or.inl ⟨hm, h⟩
  · exact Or.inr ⟨hm, h⟩

/-- The two classes in the preceding partition are disjoint. -/
theorem not_rank_and_nonRank (m : ℕ) : ¬ (twinRank m ∧ nonRank m) := by
  rintro ⟨⟨_, hp⟩, ⟨_, hnp⟩⟩
  exact hnp hp

/-- Example 1: every explicitly listed twin rank, without interpreting the ellipsis. -/
theorem example1_twinRanks :
    ∀ m ∈ ([1, 2, 3, 5, 7, 10, 12, 17, 18] : List ℕ), twinRank m := by decide

/-- Example 1: the corresponding explicitly listed twin indices. -/
theorem example1_twinIndices :
    ([1, 2, 3, 5, 7, 10, 12, 17, 18] : List ℕ).map twinIndex =
      [6, 12, 18, 30, 42, 60, 72, 102, 108] := by decide

/-- Example 1: every explicitly listed non-rank. -/
theorem example1_nonRanks :
    ∀ m ∈ ([4, 6, 8, 9, 11, 13, 14, 15, 16, 19] : List ℕ), nonRank m := by decide

end Weber
