import Target
import Mathlib.Data.Nat.Find

/-- At indices 3q with q positive, this bit is the displacement from 7(3q+1). -/
private def gapMark (upper : Bool) (q : ℕ) : Bool :=
  if q = 0 then true
  else if q % 3 = 0 then !upper
  else if q % 3 = 1 then !(gapMark upper (q / 3))
  else !(gapMark upper ((2 * q - 1) / 3))
termination_by q
decreasing_by all_goals omega

private def gapResidue (upper : Bool) (n : ℕ) : ℕ :=
  if n = 0 then (if upper then 2 else 1)
  else if n % 3 = 0 then (if gapMark upper (n / 3) then 1 else 0)
  else if upper then 1 else 0

private theorem gapResidue_le (upper : Bool) (n : ℕ) : gapResidue upper n ≤ 2 := by
  unfold gapResidue
  split
  · cases upper <;> decide
  · split <;> split <;> decide

private def gapA (upper : Bool) (n : ℕ) : ℕ :=
  7 * (n + 1) + gapResidue upper n

private def gapB (upper : Bool) (t : ℕ) : ℕ :=
  let q := t / 6
  let r := t % 6
  if q = 0 then r + 1
  else 7 * q + r + (if gapResidue upper (q - 1) ≤ r then 1 else 0)

private theorem gapB_block (upper : Bool) (q r : ℕ) (hr : r < 6) :
    gapB upper (6 * q + r) =
      if q = 0 then r + 1
      else 7 * q + r + (if gapResidue upper (q - 1) ≤ r then 1 else 0) := by
  unfold gapB
  rw [show (6 * q + r) / 6 = q by omega, show (6 * q + r) % 6 = r by omega]

private theorem gapB_bounds (upper : Bool) (t : ℕ) :
    0 < gapB upper t ∧ 7 * (t / 6) ≤ gapB upper t ∧
      gapB upper t < 7 * (t / 6 + 1) := by
  unfold gapB
  dsimp only
  split
  · omega
  · split <;> omega

private theorem gapB_mono (upper : Bool) : StrictMono (gapB upper) := by
  intro t v htv
  rcases eq_or_lt_of_le (show t / 6 ≤ v / 6 by omega) with heq | hlt
  · have hrem : t % 6 < v % 6 := by omega
    unfold gapB
    dsimp only
    rw [heq]
    split
    · omega
    · split <;> split <;> omega
  · have ht := (gapB_bounds upper t).2.2
    have hv := (gapB_bounds upper v).2.1
    omega

private theorem gapB_disjoint (upper : Bool) (i j : ℕ) : gapA upper i ≠ gapB upper j := by
  intro h
  have hA := gapResidue_le upper i
  have hB := (gapB_bounds upper j).2
  unfold gapA at h
  have hq : j / 6 = i + 1 := by omega
  unfold gapB at h
  dsimp only at h
  rw [hq, ite_eq_right (by omega), Nat.add_sub_cancel] at h
  split at h <;> omega

private theorem gapAB_covers (upper : Bool) (x : ℕ) (hx : 0 < x) :
    (∃ i, gapA upper i = x) ∨ (∃ j, gapB upper j = x) := by
  let q := x / 7
  let s := x % 7
  have hs : s < 7 := by dsimp [s]; omega
  have hxs : x = 7 * q + s := by dsimp [q, s]; omega
  by_cases hq : q = 0
  · right
    refine ⟨6 * q + (s - 1), ?_⟩
    rw [gapB_block upper q (s - 1) (by omega), ite_eq_left hq]
    omega
  · rcases lt_trichotomy s (gapResidue upper (q - 1)) with hlt | heq | hgt
    · right
      have hres := gapResidue_le upper (q - 1)
      refine ⟨6 * q + s, ?_⟩
      rw [gapB_block upper q s (by omega), ite_eq_right hq, ite_eq_right (by omega)]
      omega
    · left
      refine ⟨q - 1, ?_⟩
      unfold gapA
      omega
    · right
      refine ⟨6 * q + (s - 1), ?_⟩
      rw [gapB_block upper q (s - 1) (by omega), ite_eq_right hq, ite_eq_left (by omega)]
      omega

private theorem gapB_two (upper : Bool) (q : ℕ) : gapB upper (6 * q + 2) = 7 * q + 3 := by
  rw [gapB_block upper q 2 (by decide)]
  split
  · omega
  · rw [ite_eq_left (gapResidue_le upper (q - 1))]

private theorem gapB_four (upper : Bool) (q : ℕ) : gapB upper (6 * q + 4) = 7 * q + 5 := by
  rw [gapB_block upper q 4 (by decide)]
  split
  · omega
  · have := gapResidue_le upper (q - 1)
    rw [ite_eq_left (by omega)]

private theorem gapResidue_other (upper : Bool) {n : ℕ} (h : n % 3 ≠ 0) :
    gapResidue upper n = (if upper then 1 else 0) := by
  rw [gapResidue, ite_eq_right (by omega), ite_eq_right h]

private theorem gapResidue_multiple (upper : Bool) {n : ℕ} (h : n % 3 = 0) :
    (if gapResidue upper n ≤ 0 then 1 else 0 : ℕ) =
      if gapMark upper (n / 3) then 0 else 1 := by
  by_cases hn : n = 0
  · subst n
    cases upper <;> simp [gapResidue, gapMark]
  · rw [gapResidue, ite_eq_right hn, ite_eq_left h]
    cases gapMark upper (n / 3) <;> decide

private theorem gapB_zero_slot (upper : Bool) (q : ℕ) (hq : 0 < q) :
    gapB upper (6 * q) = 7 * q + (if gapResidue upper (q - 1) ≤ 0 then 1 else 0) := by
  simpa [Nat.ne_of_gt hq] using gapB_block upper q 0 (by decide)

private theorem gap_equation (upper : Bool) (n : ℕ) :
    gapA upper n = gapB upper (2 * n) + gapB upper (4 * n) + (if upper then 7 else 6) := by
  by_cases hn : n = 0
  · subst n
    cases upper <;> decide
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · let q := n / 3
    have hq : 0 < q := by dsimp [q]; omega
    have hnq : n = 3 * q := by dsimp [q]; omega
    rw [show 2 * n = 6 * q by omega, show 4 * n = 6 * (2 * q) by omega,
      gapB_zero_slot upper q hq, gapB_zero_slot upper (2 * q) (by omega)]
    unfold gapA
    rw [gapResidue, ite_eq_right hn, ite_eq_left h]
    change 7 * (n + 1) + (if gapMark upper q then 1 else 0) =
      7 * q + (if gapResidue upper (q - 1) ≤ 0 then 1 else 0) +
      (7 * (2 * q) + (if gapResidue upper (2 * q - 1) ≤ 0 then 1 else 0)) +
      (if upper then 7 else 6)
    rw [gapMark.eq_1 upper q, ite_eq_right (Nat.ne_of_gt hq)]
    rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h0 | h1 | h2
    · rw [ite_eq_left h0, gapResidue_other upper (n := q - 1) (by omega),
        gapResidue_other upper (n := 2 * q - 1) (by omega)]
      cases upper <;> simp <;> omega
    · rw [ite_eq_right (show q % 3 ≠ 0 by omega), ite_eq_left h1,
        gapResidue_multiple upper (n := q - 1) (by omega),
        gapResidue_other upper (n := 2 * q - 1) (by omega),
        show (q - 1) / 3 = q / 3 by omega]
      cases upper <;> cases gapMark _ (q / 3) <;> simp <;> omega
    · rw [ite_eq_right (show q % 3 ≠ 0 by omega), ite_eq_right (show q % 3 ≠ 1 by omega),
        gapResidue_other upper (n := q - 1) (by omega),
        gapResidue_multiple upper (n := 2 * q - 1) (by omega)]
      cases upper <;> cases gapMark _ ((2 * q - 1) / 3) <;> simp <;> omega
  · rw [show 2 * n = 6 * (n / 3) + 2 by omega,
      show 4 * n = 6 * (2 * (n / 3)) + 4 by omega, gapB_two, gapB_four]
    unfold gapA
    rw [gapResidue_other upper (by omega)]
    cases upper <;> simp <;> omega
  · rw [show 2 * n = 6 * (n / 3) + 4 by omega,
      show 4 * n = 6 * (2 * (n / 3) + 1) + 2 by omega, gapB_four, gapB_two]
    unfold gapA
    rw [gapResidue_other upper (by omega)]
    cases upper <;> simp <;> omega

private theorem gap_models (upper : Bool) :
    KimberlingMosesGapSolution (if upper then 7 else 6) (gapA upper) (gapB upper) := by
  refine ⟨?_, gapB_mono upper, ?_, fun j => (gapB_bounds upper j).1,
    gapB_disjoint upper, gapAB_covers upper, rfl, gap_equation upper⟩
  · intro i j hij
    have := gapResidue_le upper i
    unfold gapA
    omega
  · intro i
    unfold gapA
    omega

private def gapAgrees (q : ℕ) : Prop :=
  gapMark false q = gapMark true q

private theorem gap_agrees_zero : gapAgrees 0 := by
  simp [gapAgrees, gapMark.eq_1 false 0, gapMark.eq_1 true 0]

private theorem gap_agrees_multiple {q : ℕ} (hq : 0 < q) (h : q % 3 = 0) :
    ¬ gapAgrees q := by
  unfold gapAgrees
  rw [gapMark.eq_1 false q, gapMark.eq_1 true q]
  simp [Nat.ne_of_gt hq, h]

private theorem gap_agrees_one {q : ℕ} (h : q % 3 = 1) :
    gapAgrees q ↔ gapAgrees (q / 3) := by
  unfold gapAgrees
  rw [gapMark.eq_1 false q, gapMark.eq_1 true q]
  simp [show q ≠ 0 by omega, h]

private theorem gap_agrees_two {q : ℕ} (h : q % 3 = 2) :
    gapAgrees q ↔ gapAgrees ((2 * q - 1) / 3) := by
  unfold gapAgrees
  rw [gapMark.eq_1 false q, gapMark.eq_1 true q]
  simp [show q ≠ 0 by omega, show q % 3 ≠ 0 by omega, show q % 3 ≠ 1 by omega]

private theorem gap_coincidence_iff (n : ℕ) :
    n ∈ kimberlingMosesCoincidences (gapA false) (gapA true) ↔
      0 < n ∧ n % 3 = 0 ∧ gapAgrees (n / 3) := by
  change ((gapA true n : ℤ) - (gapA false n : ℤ) = 0) ↔ _
  by_cases hn : n = 0
  · subst n
    simp [gapA, gapResidue]
  by_cases h : n % 3 = 0
  · simp only [gapA, gapResidue, ite_eq_right hn, ite_eq_left h, gapAgrees]
    cases gapMark false (n / 3) <;> cases gapMark true (n / 3) <;>
      simp_all <;> omega
  · simp only [gapA, gapResidue, ite_eq_right hn, ite_eq_right h, Bool.false_eq_true,
      ite_false, ite_true]
    omega

private theorem gap_progression (k x u : ℕ) (hu : u % 3 ≠ 0) :
    ∃ r j : ℕ, ∀ t : ℕ, ¬ gapAgrees (x + 3 ^ k * u * (r + 3 ^ j * t)) := by
  induction k generalizing x u with
  | zero =>
    have hex : ∃ r : ℕ, 0 < x + u * r ∧ (x + u * r) % 3 = 0 := by
      rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hx | hx | hx
      · exact ⟨3, by omega, by omega⟩
      · by_cases h : u % 3 = 1
        · exact ⟨2, by omega, by omega⟩
        · exact ⟨1, by omega, by omega⟩
      · by_cases h : u % 3 = 1
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨2, by omega, by omega⟩
    obtain ⟨r, hp, hr⟩ := hex
    refine ⟨r, 1, fun t => ?_⟩
    have he : x + 3 ^ 0 * u * (r + 3 ^ 1 * t) = (x + u * r) + 3 * (u * t) := by
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_one, Nat.mul_add, Nat.add_assoc]
      congr 1
      ac_rfl
    rw [he]
    exact gap_agrees_multiple (by omega) (by omega)
  | succ k ih =>
    have he (s : ℕ) : x + 3 ^ (k + 1) * u * s = x + 3 * (3 ^ k * u * s) := by
      rw [Nat.pow_succ]
      ac_rfl
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hx | hx | hx
    · refine ⟨1, 0, fun t => ?_⟩
      rw [he]
      have hp : 0 < 3 ^ k * u * (1 + 3 ^ 0 * t) :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) (by omega)
      exact gap_agrees_multiple (by omega) (by omega)
    · obtain ⟨r, j, h⟩ := ih (x / 3) u hu
      refine ⟨r, j, fun t => ?_⟩
      rw [he, gap_agrees_one (by omega),
        show (x + 3 * (3 ^ k * u * (r + 3 ^ j * t))) / 3 =
          x / 3 + 3 ^ k * u * (r + 3 ^ j * t) by omega]
      exact h t
    · obtain ⟨r, j, h⟩ := ih ((2 * x - 1) / 3) (2 * u) (by omega)
      refine ⟨r, j, fun t => ?_⟩
      rw [he, gap_agrees_two (by omega)]
      have hquot :
          (2 * (x + 3 * (3 ^ k * u * (r + 3 ^ j * t))) - 1) / 3 =
            (2 * x - 1) / 3 + 3 ^ k * (2 * u) * (r + 3 ^ j * t) := by
        calc
          _ = (2 * x - 1) / 3 + 2 * (3 ^ k * u * (r + 3 ^ j * t)) := by omega
          _ = _ := by ac_rfl
      rw [hquot]
      exact h t

private theorem gap_empty_blocks (len bound : ℕ) :
    ∃ x k : ℕ, bound ≤ x ∧ ∀ i < len, ∀ t : ℕ, ¬ gapAgrees (x + 3 ^ k * t + i) := by
  induction len with
  | zero => exact ⟨bound, 0, le_rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ len ih =>
    obtain ⟨x, k, hbound, hx⟩ := ih
    obtain ⟨r, j, hr⟩ := gap_progression k (x + len) 1 (by decide)
    refine ⟨x + 3 ^ k * r, k + j, by omega, fun i hi t => ?_⟩
    have he : x + 3 ^ k * r + 3 ^ (k + j) * t = x + 3 ^ k * (r + 3 ^ j * t) := by
      rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    rw [he]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · simpa only [Nat.mul_one, Nat.add_right_comm] using hr t
    · exact hx i hlt (r + 3 ^ j * t)

private theorem gap_has_later (bound : ℕ) :
    ∃ n > bound, n ∈ kimberlingMosesCoincidences (gapA false) (gapA true) := by
  have h : ∃ q > bound, gapAgrees q := by
    induction bound with
    | zero =>
      exact ⟨1, by decide, (gap_agrees_one (q := 1) (by decide)).mpr gap_agrees_zero⟩
    | succ bound ih =>
      obtain ⟨q, hq, hm⟩ := ih
      exact ⟨3 * q + 1, by omega, (gap_agrees_one (by omega)).mpr
        (by rwa [show (3 * q + 1) / 3 = q by omega])⟩
  obtain ⟨q, hq, hm⟩ := h
  exact ⟨3 * q, by omega, (gap_coincidence_iff _).mpr
    ⟨by omega, by omega, by rwa [show 3 * q / 3 = q by omega]⟩⟩

private theorem gap_sample_infinite :
    (kimberlingMosesGaps (kimberlingMosesCoincidences (gapA false) (gapA true))).Infinite := by
  classical
  let T := kimberlingMosesCoincidences (gapA false) (gapA true)
  change (kimberlingMosesGaps T).Infinite
  intro hfinite
  have finite_bound (s : Set ℕ) (hs : s.Finite) : ∃ m, ∀ d ∈ s, d ≤ m := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨max a m, fun d hd => ?_⟩
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact Nat.le_max_left _ _
      · exact (hm d hd).trans (Nat.le_max_right _ _)
  obtain ⟨bound, hbound⟩ := finite_bound _ hfinite
  have h3 : 3 ∈ T := (gap_coincidence_iff _).mpr
    ⟨by decide, by decide, (gap_agrees_one (q := 1) (by decide)).mpr gap_agrees_zero⟩
  obtain ⟨x, k, hx, hempty⟩ := gap_empty_blocks (bound + 1) 2
  have hinterval (n : ℕ) (hl : 3 * x ≤ n) (hr : n < 3 * x + bound + 1) : n ∉ T := by
    intro hn
    obtain ⟨_, _, hmark⟩ := (gap_coincidence_iff n).mp hn
    have he := hempty (n / 3 - x) (by omega) 0
    exact he (by simpa only [Nat.mul_zero, Nat.add_zero,
      show x + (n / 3 - x) = n / 3 by omega] using hmark)
  let i := Nat.findGreatest (· ∈ T) (3 * x - 1)
  have hi_le : i ≤ 3 * x - 1 := Nat.findGreatest_le _
  have hi_ge : 3 ≤ i := by
    have hle : 3 ≤ 3 * x - 1 := by omega
    exact Nat.le_of_not_gt fun h => Nat.findGreatest_is_greatest h hle h3
  have hi : i ∈ T := Nat.findGreatest_of_ne_zero rfl (by omega)
  have hnext : ∃ n, 3 * x ≤ n ∧ n ∈ T := by
    obtain ⟨n, hn, hm⟩ := gap_has_later (3 * x)
    exact ⟨n, Nat.le_of_lt hn, hm⟩
  let j := Nat.find hnext
  have hj := Nat.find_spec hnext
  have hj_ge : 3 * x + bound + 1 ≤ j := by
    by_contra h
    exact hinterval j hj.1 (by omega) hj.2
  have hgap : j - i ∈ kimberlingMosesGaps T := by
    refine ⟨i, j, hi, hj.2, by omega, fun n hni hnj => ?_, rfl⟩
    by_cases hn : n < 3 * x
    · exact Nat.findGreatest_is_greatest hni (by omega)
    · exact fun hm => Nat.find_min hnext hnj ⟨by omega, hm⟩
  have hle : j - i ≤ bound := hbound _ hgap
  omega

-- The prefix uniqueness argument follows KimberlingMosesConjectures14To16.lean
-- at TrureTuring commit 0f32282effa807a75103fd2a4049cebab2bf2f71.
-- Two increasing enumerations with the same values below a bound agree there.
private theorem gap_matching_prefix {B B' : ℕ → ℕ} (hB : StrictMono B) (hB' : StrictMono B')
    {bound : ℕ}
    (hmem : ∀ x < bound, (∃ j, B j = x) ↔ (∃ j, B' j = x)) :
    ∀ j, B j < bound → B j = B' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hsmall
    obtain ⟨i, hi⟩ := (hmem _ hsmall).mp ⟨j, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h := ih i hij ((hB hij).trans hsmall)
      have := hB hij
      omega
    · exact hi.symm
    · have hb' := hB' hji
      rw [hi] at hb'
      obtain ⟨l, hl⟩ := (hmem _ (hb'.trans hsmall)).mpr ⟨j, rfl⟩
      have hlj : l < j := by
        by_contra h
        have := hB.monotone (by omega : j ≤ l)
        omega
      have h := ih l hlj (by omega)
      have := hB' hlj
      omega

private theorem gap_no_smaller_a {c : ℕ} {A B A' B' : ℕ → ℕ}
    (s : KimberlingMosesGapSolution c A B) (s' : KimberlingMosesGapSolution c A' B') {n : ℕ}
    (agree : ∀ i < n, A i = A' i) : ¬ A n < A' n := by
  intro hlt
  have hprefix : ∀ x < A n, (∃ j, B j = x) ↔ (∃ j, B' j = x) := by
    intro x hx
    constructor
    · rintro ⟨j, hj⟩
      rcases s'.covers x (hj ▸ s.b_pos j) with ⟨i, hi⟩ | hmem
      · have hin : i < n := by
          by_contra h
          have := s'.a_mono.monotone (by omega : n ≤ i)
          omega
        exact False.elim (s.disjoint i j (by rw [agree i hin, hi, hj]))
      · exact hmem
    · rintro ⟨j, hj⟩
      rcases s.covers x (hj ▸ s'.b_pos j) with ⟨i, hi⟩ | hmem
      · have hin : i < n := by
          by_contra h
          have := s.a_mono.monotone (by omega : n ≤ i)
          omega
        exact False.elim (s'.disjoint i j (by rw [← agree i hin, hi, hj]))
      · exact hmem
  have h1 : B (2 * n) < A n := by
    rw [s.equation]
    have := s.b_pos (4 * n)
    omega
  have h2 : B (4 * n) < A n := by
    rw [s.equation]
    have := s.b_pos (2 * n)
    omega
  have hEq1 := gap_matching_prefix s.b_mono s'.b_mono hprefix _ h1
  have hEq2 := gap_matching_prefix s.b_mono s'.b_mono hprefix _ h2
  rw [s.equation, s'.equation, hEq1, hEq2] at hlt
  exact (Nat.lt_irrefl _) hlt

private theorem gap_unique_first {c : ℕ} {A B A' B' : ℕ → ℕ}
    (s : KimberlingMosesGapSolution c A B) (s' : KimberlingMosesGapSolution c A' B') : A = A' := by
  have ha : ∀ n, A n = A' n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      exact le_antisymm
        (Nat.le_of_not_gt (gap_no_smaller_a s' s fun i hi => (ih i hi).symm))
        (Nat.le_of_not_gt (gap_no_smaller_a s s' ih))
  exact funext ha

theorem wishpool_solution : wishpool_target_prop := by
  intro a b aNext bNext h6 h7
  rw [gap_unique_first h6 (gap_models false), gap_unique_first h7 (gap_models true)]
  exact gap_sample_infinite
