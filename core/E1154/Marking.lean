import Mathlib
import E1154.Tests

/-!
# The marking rule after Lemma 5

A parameter outside the marked squares retains at most a `1/dm` fraction of the
pairs (`mark_prop`), and the number of marked squares is at most `dm` times the
largest number of squares met by a single two-hit set (`mark_card`).
Also: binary words and truncations of a reading.
-/

open Set Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

namespace Setup

variable {I : Type} [LinearOrder I] (P : Setup I)

theorem mem_cell1_floor (m : ℕ) (u : ℝ) : u ∈ cell1 m ⌊u * 2 ^ m⌋ := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  unfold cell1
  constructor
  · rw [div_le_iff₀ h2]; exact Int.floor_le _
  · rw [le_div_iff₀ h2]; exact (Int.lt_floor_add_one _).le

theorem floor_mem_box {C u : ℝ} (m : ℕ) (hu : u ∈ Icc (-C) C) :
    ⌊u * 2 ^ m⌋ ∈ Finset.Icc (-(⌈C * 2 ^ m⌉ + 1)) (⌈C * 2 ^ m⌉ + 1) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [Finset.mem_Icc]
  constructor
  · have h1 : -C * 2 ^ m ≤ u * 2 ^ m := mul_le_mul_of_nonneg_right hu.1 h2.le
    have h3 : (⌊u * 2 ^ m⌋ : ℝ) > u * 2 ^ m - 1 := by linarith [Int.lt_floor_add_one (u * 2 ^ m)]
    have h4 : (⌈C * 2 ^ m⌉ : ℝ) ≥ C * 2 ^ m := Int.le_ceil _
    have : (-(⌈C * 2 ^ m⌉ + 1) : ℝ) < ⌊u * 2 ^ m⌋ := by linarith
    exact_mod_cast this.le
  · have h1 : u * 2 ^ m ≤ C * 2 ^ m := mul_le_mul_of_nonneg_right hu.2 h2.le
    have h3 : (⌊u * 2 ^ m⌋ : ℝ) ≤ u * 2 ^ m := Int.floor_le _
    have h4 : (⌈C * 2 ^ m⌉ : ℝ) ≥ C * 2 ^ m := Int.le_ceil _
    have : (⌊u * 2 ^ m⌋ : ℝ) ≤ ⌈C * 2 ^ m⌉ + 1 := by linarith
    exact_mod_cast this

/-- Every parameter of the box lies in a square of `sqBox`. -/
theorem cover_box (m : ℕ) {y : ℝ × ℝ} (hy : y ∈ box P.C) :
    ∃ Qd ∈ P.sqBox m, y ∈ cell2 m Qd := by
  refine ⟨(⌊y.1 * 2 ^ m⌋, ⌊y.2 * 2 ^ m⌋), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨floor_mem_box m hy.1, floor_mem_box m hy.2⟩
  · exact Set.mem_prod.mpr ⟨mem_cell1_floor m y.1, mem_cell1_floor m y.2⟩

/-- A parameter outside the marked squares keeps at most a `1/dm` fraction. -/
theorem mark_prop (j : ℕ) (I0 : Finset (ℕ × ℕ)) {y : ℝ × ℝ} (hy : y ∈ box P.C)
    (hout : ∀ Qd ∈ P.Mark j I0, y ∉ cell2 (P.bs j) Qd) :
    P.dm (P.bs j) * (I0.filter fun a => P.two j a y).card ≤ I0.card := by
  obtain ⟨Qd, hQ, hyQ⟩ := P.cover_box (P.bs j) hy
  by_cases h0 : I0.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp
  have hnm : Qd ∉ P.Mark j I0 := fun h => hout Qd h hyQ
  unfold Mark at hnm
  rw [mem_filter] at hnm
  push Not at hnm
  have hlt := hnm hQ (Nat.pos_of_ne_zero h0)
  have hsub : (I0.filter fun a => P.two j a y) ⊆
      I0.filter fun a => (cell2 (P.bs j) Qd ∩ P.TwoHit j a).Nonempty := by
    intro a ha
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, ⟨y, hyQ, hy, ha.2⟩⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hlt.le

/-- Double counting: the number of marked squares. -/
theorem mark_card (j : ℕ) (I0 : Finset (ℕ × ℕ)) (M : ℕ)
    (hM : ∀ a ∈ I0, ((P.sqBox (P.bs j)).filter fun Qd =>
      (cell2 (P.bs j) Qd ∩ P.TwoHit j a).Nonempty).card ≤ M) :
    (P.Mark j I0).card ≤ P.dm (P.bs j) * M := by
  set m := P.bs j
  set R : ℤ × ℤ → ℕ × ℕ → Prop := fun Qd a => (cell2 m Qd ∩ P.TwoHit j a).Nonempty
  by_cases h0 : I0.card = 0
  · have : P.Mark j I0 = ∅ := by
      unfold Mark; apply filter_false_of_mem; intro Qd _ h; omega
    rw [this]; simp
  have hpos : 0 < I0.card := Nat.pos_of_ne_zero h0
  -- each marked square meets at least `|I0|/dm` two-hit sets
  have h1 : (P.Mark j I0).card * I0.card ≤
      P.dm m * ∑ Qd ∈ P.Mark j I0, (I0.filter fun a => R Qd a).card := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro Qd hQd
    unfold Mark at hQd
    exact (mem_filter.mp hQd).2.2
  have h2 : ∑ Qd ∈ P.Mark j I0, (I0.filter fun a => R Qd a).card ≤
      ∑ Qd ∈ P.sqBox m, (I0.filter fun a => R Qd a).card :=
    Finset.sum_le_sum_of_subset (filter_subset _ _)
  have h3 : ∑ Qd ∈ P.sqBox m, (I0.filter fun a => R Qd a).card =
      ∑ a ∈ I0, ((P.sqBox m).filter fun Qd => R Qd a).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  have h4 : ∑ a ∈ I0, ((P.sqBox m).filter fun Qd => R Qd a).card ≤ I0.card * M := by
    calc _ ≤ ∑ _a ∈ I0, M := Finset.sum_le_sum hM
      _ = _ := by simp
  have h5 : (P.Mark j I0).card * I0.card ≤ (P.dm m * M) * I0.card := by
    calc _ ≤ _ := h1
      _ ≤ P.dm m * (I0.card * M) := Nat.mul_le_mul_left _ (h2.trans (h3 ▸ h4))
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h5 hpos

/-! ## Binary words of a reading -/

theorem word_succ (R : Reading I) (n : ℕ) (x : Path I) :
    R.word (n + 1) x = 2 * R.word n x + (if R.digit n x then 1 else 0) := by
  unfold Reading.word
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj := mem_range.mp hj
    split
    · rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
    · simp
  · simp

theorem word_lt (R : Reading I) (n : ℕ) (x : Path I) : R.word n x < 2 ^ n := by
  induction n with
  | zero => simp [Reading.word]
  | succ n ih =>
    rw [word_succ, pow_succ]
    split <;> omega

theorem word_prefix (R : Reading I) (N p : ℕ) (hNp : N ≤ p) (x : Path I) :
    ∃ r < 2 ^ (p - N), R.word p x = R.word N x * 2 ^ (p - N) + r := by
  induction p, hNp using Nat.le_induction with
  | base => exact ⟨0, by simp, by simp⟩
  | succ p hNp ih =>
    obtain ⟨r, hr, he⟩ := ih
    refine ⟨2 * r + (if R.digit p x then 1 else 0), ?_, ?_⟩
    · rw [show p + 1 - N = (p - N) + 1 by omega, pow_succ]
      split <;> omega
    · rw [word_succ, he, show p + 1 - N = (p - N) + 1 by omega, pow_succ]
      ring

theorem trunc_eq_word (R : Reading I) (n : ℕ) (x : Path I) :
    R.trunc n x = R.word n x / 2 ^ n := by
  induction n with
  | zero => simp [Reading.trunc, Reading.word]
  | succ n ih =>
    have h1 : R.trunc (n + 1) x = R.trunc n x + bit (R.digit n x) * (1 / 2 : ℝ) ^ (n + 1) := by
      unfold Reading.trunc; rw [Finset.sum_range_succ]
    rw [h1, ih, word_succ]
    push_cast
    rw [one_div, inv_pow]
    unfold bit
    split <;> · field_simp; ring

/-- Words of length `N` that are not neighbours give truncations at least `2^{-N}` apart. -/
theorem sep_of_words (R : Reading I) (N p : ℕ) (hNp : N ≤ p) (x x' : Path I)
    (h : R.word N x + 2 ≤ R.word N x' ∨ R.word N x' + 2 ≤ R.word N x) :
    (2 : ℝ) ^ p / 2 ^ N ≤ |(R.word p x : ℝ) - R.word p x'| := by
  obtain ⟨r, hr, he⟩ := word_prefix R N p hNp x
  obtain ⟨r', hr', he'⟩ := word_prefix R N p hNp x'
  have hpow : (2 : ℝ) ^ p / 2 ^ N = 2 ^ (p - N) := by
    rw [pow_sub₀ (2 : ℝ) (by norm_num) hNp, div_eq_mul_inv]
  rw [hpow, he, he']
  have hr1 : (r : ℝ) + 1 ≤ 2 ^ (p - N) := by exact_mod_cast hr
  have hr1' : (r' : ℝ) + 1 ≤ 2 ^ (p - N) := by exact_mod_cast hr'
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr0' : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have hP : (0 : ℝ) < 2 ^ (p - N) := by positivity
  push_cast
  rcases h with h | h
  · have h' : (R.word N x : ℝ) + 2 ≤ R.word N x' := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have h' : (R.word N x' : ℝ) + 2 ≤ R.word N x := by exact_mod_cast h
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

end Setup

end

end E1154
