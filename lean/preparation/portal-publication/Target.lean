import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Basic

/-- A zero-indexed complementary solution of equation (11) at offset c. -/
structure KimberlingMosesGapSolution (c : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ j, 0 < b j
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)
  b_zero : b 0 = 1
  equation : ∀ n, a n = b (2 * n) + b (4 * n) + c

/-- The indices in T(c, 0), given the first sequences at c and c + 1. -/
def kimberlingMosesCoincidences (a aNext : ℕ → ℕ) : Set ℕ :=
  {n | (aNext n : ℤ) - (a n : ℤ) = 0}

/-- Distinct gaps between consecutive members, even when there are finitely many. -/
def kimberlingMosesGaps (T : Set ℕ) : Set ℕ :=
  {d | ∃ i j, i ∈ T ∧ j ∈ T ∧ i < j ∧
    (∀ k, i < k → k < j → k ∉ T) ∧ d = j - i}

/-- Kimberling–Moses, §4 p. 11, Example 12 with no index cutoff. -/
def wishpool_target_prop : Prop :=
  ∀ a b aNext bNext : ℕ → ℕ,
    KimberlingMosesGapSolution 6 a b →
    KimberlingMosesGapSolution 7 aNext bNext →
    (kimberlingMosesGaps (kimberlingMosesCoincidences a aNext)).Infinite
