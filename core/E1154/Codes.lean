import Mathlib
import E1154.Dimension

/-!
# Dyadic codes (Lemma 3 of the paper) and the slalom sets

A *code* is a sequence of finite lists of closed dyadic cells, one list per level.
It represents the limsup of the unions of its lists. A code has exponent `b`
when level `n ≥ 1` carries at most `2^{bn}` cells (equivalently at most
`⌊2^{bn}⌋`, since the count is an integer).

* `code_of_dimH_lt` : every set of dimension `< b` lies in the set of a code of
  exponent `b` (first half of Lemma 3), on the line and in the plane.
* `dimH_limsup_le`  : the set of a code of (eventual) exponent `b` has dimension
  `≤ b` (second half of Lemma 3).
* `slalom_dimH_zero`: the slalom set `Z(S)` of §3 has dimension zero.

Everything uses Mathlib's `dimH` and `hausdorffMeasure`; nothing is assumed.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace E1154

noncomputable section

/-! ## The constants `N_k`, `B_k` of §3 -/

/-- `N_k = 2^{ex k}` with `ex 0 = 16`, `ex (k+1) = N_k`. -/
def ex : ℕ → ℕ
  | 0 => 16
  | k + 1 => 2 ^ ex k

/-- `N_0 = 2^16`, `N_{k+1} = 2^{N_k}`. -/
def Nk (k : ℕ) : ℕ := 2 ^ ex k

/-- `B_k = √N_k`. -/
def Bk (k : ℕ) : ℕ := 2 ^ (ex k / 2)

theorem Nk_zero : Nk 0 = 2 ^ 16 := rfl
theorem Nk_succ (k : ℕ) : Nk (k + 1) = 2 ^ Nk k := rfl

theorem ex_even (k : ℕ) : 2 ∣ ex k := by
  cases k with
  | zero => exact ⟨8, rfl⟩
  | succ k =>
    show 2 ∣ 2 ^ ex k
    have : ex k ≠ 0 := by cases k <;> simp [ex]
    exact dvd_pow_self 2 this

theorem Bk_sq (k : ℕ) : Bk k * Bk k = Nk k := by
  obtain ⟨e, he⟩ := ex_even k
  simp only [Bk, Nk, he, ← pow_add]
  congr 1
  omega

theorem ex_ge (k : ℕ) : 2 * k + 16 ≤ ex k := by
  induction k with
  | zero => simp [ex]
  | succ k ih =>
    show 2 * (k + 1) + 16 ≤ 2 ^ ex k
    have h1 : ex k < 2 ^ ex k := Nat.lt_two_pow_self
    have h2 : 2 * ex k ≤ 2 ^ ex k := by
      have : 2 ^ ex k = 2 * 2 ^ (ex k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]
      have : ex k - 1 < 2 ^ (ex k - 1) := Nat.lt_two_pow_self
      omega
    omega

theorem le_Bk (k : ℕ) : k ≤ Bk k := by
  have h := ex_ge k
  have : k < 2 ^ (ex k / 2) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
  exact this.le

theorem Bk_pos (k : ℕ) : 0 < Bk k := by simp [Bk]

theorem Bk_even (k : ℕ) : 2 ∣ Bk k := by
  have h := ex_ge k
  unfold Bk
  exact dvd_pow_self 2 (by omega)

/-! ## Cells and codes -/

/-- The closed dyadic interval `[j 2^{-n}, (j+1) 2^{-n}]`. -/
def cell1 (n : ℕ) (j : ℤ) : Set ℝ := Icc ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)

/-- The closed dyadic square of level `n`. -/
def cell2 (n : ℕ) (j : ℤ × ℤ) : Set (ℝ × ℝ) := cell1 n j.1 ×ˢ cell1 n j.2

/-- A code: a finite list of cells at each level. -/
abbrev Code (κ : Type) := ℕ → Finset κ

/-- The limsup represented by a code. -/
def limsupSet {X κ : Type*} (cell : ℕ → κ → Set X) (c : ℕ → Finset κ) : Set X :=
  {x | ∀ N, ∃ n ≥ N, ∃ j ∈ c n, x ∈ cell n j}

/-- Exponent `b`: at most `2^{bn}` cells at each level `n ≥ 1`. -/
def HasExponent {κ : Type*} (c : ℕ → Finset κ) (b : ℝ) : Prop :=
  ∀ n, 1 ≤ n → ((c n).card : ℝ) ≤ (2 : ℝ) ^ (b * n)

/-- Line codes and plane codes. -/
abbrev LineCode := Code ℤ
abbrev PlaneCode := Code (ℤ × ℤ)

/-- The set `O_n`: the union of the level-`n` cells of a line code. -/
def unionAt (c : LineCode) (n : ℕ) : Set ℝ := ⋃ j ∈ c n, cell1 n j

theorem limsupSet_eq_visits {X κ : Type*} (cell : ℕ → κ → Set X) (c : ℕ → Finset κ) :
    limsupSet cell c = Erdos1154.visits (fun n (j : {j // j ∈ c n}) => cell n j) := by
  ext x
  simp only [limsupSet, Erdos1154.visits, Set.mem_ofPred_eq]
  constructor
  · intro h N; obtain ⟨n, hn, j, hj, hx⟩ := h N; exact ⟨n, hn, ⟨j, hj⟩, hx⟩
  · intro h N; obtain ⟨n, hn, ⟨j, hj⟩, hx⟩ := h N; exact ⟨n, hn, j, hj, hx⟩

/-! ## Elementary facts about cells -/

theorem two_pow_pos' (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity

theorem ediam_cell1 (n : ℕ) (j : ℤ) : ediam (cell1 n j) = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [cell1, Real.ediam_Icc]
  have : ((j : ℝ) + 1) / 2 ^ n - (j : ℝ) / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ := by ring
  rw [this, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.inv_pow]
  simp

theorem ediam_cell2 (n : ℕ) (j : ℤ × ℤ) : ediam (cell2 n j) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  apply ediam_le
  rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩ ⟨b1, b2⟩ ⟨hb1, hb2⟩
  rw [Prod.edist_eq]
  refine max_le ?_ ?_
  · rw [← ediam_cell1 n j.1]; exact edist_le_ediam_of_mem ha1 hb1
  · rw [← ediam_cell1 n j.2]; exact edist_le_ediam_of_mem ha2 hb2

/-- The three cells around a point. -/
def three (m : ℕ) (t : ℝ) : Finset ℤ := {⌊t * 2 ^ m⌋ - 1, ⌊t * 2 ^ m⌋, ⌊t * 2 ^ m⌋ + 1}

/-- A point within `2^{-m}` of `a` lies in one of three consecutive cells. -/
theorem mem_three_cells (m : ℕ) (a y : ℝ) (h : |y - a| ≤ (2⁻¹ : ℝ) ^ m) :
    ∃ j ∈ three m a, y ∈ cell1 m j := by
  set J := ⌊a * 2 ^ m⌋ with hJ
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (J : ℝ) ≤ a * 2 ^ m := Int.floor_le _
  have h2 : a * 2 ^ m < J + 1 := Int.lt_floor_add_one _
  have hm : (2⁻¹ : ℝ) ^ m * 2 ^ m = 1 := by rw [inv_pow]; field_simp
  have hy := abs_le.mp h
  have hy1 : (y - a) * 2 ^ m ≤ 1 := by nlinarith
  have hy2 : -1 ≤ (y - a) * 2 ^ m := by nlinarith
  simp only [three, cell1, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, mem_Icc]
  rw [div_le_iff₀ hp, le_div_iff₀ hp, div_le_iff₀ hp, le_div_iff₀ hp, div_le_iff₀ hp,
    le_div_iff₀ hp]
  push_cast
  by_cases c1 : y * 2 ^ m ≤ J
  · left; constructor <;> nlinarith
  · by_cases c2 : y * 2 ^ m ≤ J + 1
    · right; left; constructor <;> linarith
    · right; right; constructor <;> nlinarith

/-- Covering property on the line: a nonempty set of diameter at most `2^{-m}`
is covered by at most three cells of level `m`. -/
theorem cover1 (m : ℕ) (s : Set ℝ) (hs : s.Nonempty) (hd : ediam s ≤ (2⁻¹ : ℝ≥0∞) ^ m) :
    ∃ F : Finset ℤ, F.card ≤ 3 ∧ s ⊆ ⋃ j ∈ F, cell1 m j := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨three m a, Finset.card_le_three, ?_⟩
  intro y hy
  have hed : edist y a ≤ (2⁻¹ : ℝ≥0∞) ^ m := (edist_le_ediam_of_mem hy ha).trans hd
  have : |y - a| ≤ (2⁻¹ : ℝ) ^ m := by
    rw [edist_dist, Real.dist_eq] at hed
    have h' : ENNReal.ofReal |y - a| ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; simpa using hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
  obtain ⟨j, hj, hyj⟩ := mem_three_cells m a y this
  exact mem_biUnion hj hyj

theorem cover2 (m : ℕ) (s : Set (ℝ × ℝ)) (hs : s.Nonempty)
    (hd : ediam s ≤ (2⁻¹ : ℝ≥0∞) ^ m) :
    ∃ F : Finset (ℤ × ℤ), F.card ≤ 9 ∧ s ⊆ ⋃ j ∈ F, cell2 m j := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨three m a.1 ×ˢ three m a.2, ?_, ?_⟩
  · rw [Finset.card_product]
    have h1 : (three m a.1).card ≤ 3 := Finset.card_le_three
    have h2 : (three m a.2).card ≤ 3 := Finset.card_le_three
    have := Nat.mul_le_mul h1 h2
    omega
  · intro y hy
    have hed : edist y a ≤ (2⁻¹ : ℝ≥0∞) ^ m := (edist_le_ediam_of_mem hy ha).trans hd
    rw [Prod.edist_eq] at hed
    have conv : ∀ u v : ℝ, edist u v ≤ (2⁻¹ : ℝ≥0∞) ^ m → |u - v| ≤ (2⁻¹ : ℝ) ^ m := by
      intro u v h
      rw [edist_dist, Real.dist_eq] at h
      have h' : ENNReal.ofReal |u - v| ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ m) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
        simpa using h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
    obtain ⟨j1, hj1, hy1⟩ := mem_three_cells m a.1 y.1 (conv _ _ (le_of_max_le_left hed))
    obtain ⟨j2, hj2, hy2⟩ := mem_three_cells m a.2 y.2 (conv _ _ (le_of_max_le_right hed))
    exact mem_biUnion (x := (j1, j2)) (Finset.mem_product.mpr ⟨hj1, hj2⟩)
      (show y ∈ cell2 m (j1, j2) from Set.mem_prod.mpr ⟨hy1, hy2⟩)

/-! ## Second half of Lemma 3: a code of exponent `b` has dimension `≤ b` -/

section Upper

variable {X κ : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Cost of level `n` at exponent `b'`, if level `n` carries at most `2^{bn}` cells. -/
theorem level_cost (b b' : ℝ) (hb' : 0 < b') (n : ℕ) (F : Finset κ) (cell : κ → Set X)
    (hdiam : ∀ j, ediam (cell j) ≤ (2⁻¹ : ℝ≥0∞) ^ n)
    (hcard : (F.card : ℝ) ≤ (2 : ℝ) ^ (b * n)) :
    ∑' j : {j // j ∈ F}, ediam (cell j) ^ b' ≤
      ((2 : ℝ≥0∞) ^ (b - b')) ^ n := by
  rw [tsum_fintype]
  calc ∑ j : {j // j ∈ F}, ediam (cell j) ^ b'
      ≤ ∑ _j : {j // j ∈ F}, ((2⁻¹ : ℝ≥0∞) ^ n) ^ b' :=
        Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (hdiam j) hb'.le
    _ = (F.card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ n) ^ b' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (b * n)) * ((2⁻¹ : ℝ≥0∞) ^ n) ^ b' := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard
    _ = ((2 : ℝ≥0∞) ^ (b - b')) ^ n := by
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ←
          ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _
          (by norm_num) (by norm_num)]
        congr 1; ring

/-- The second half of Lemma 3, with the exponent bound required only eventually. -/
theorem dimH_limsup_le (cell : ℕ → κ → Set X)
    (hdiam : ∀ n j, ediam (cell n j) ≤ (2⁻¹ : ℝ≥0∞) ^ n)
    (c : ℕ → Finset κ) (b : ℝ) (hb : 0 ≤ b) (n₀ : ℕ)
    (hc : ∀ n, n₀ ≤ n → ((c n).card : ℝ) ≤ (2 : ℝ) ^ (b * n)) :
    dimH (limsupSet cell c) ≤ ENNReal.ofReal b := by
  -- the levels below n₀ do not matter
  let c' : ℕ → Finset κ := fun n => if n₀ ≤ n then c n else ∅
  have heq : limsupSet cell c = limsupSet cell c' := by
    ext x; simp only [limsupSet, Set.mem_ofPred_eq, c']
    constructor
    · intro h N
      obtain ⟨n, hn, j, hj, hx⟩ := h (max N n₀)
      exact ⟨n, le_of_max_le_left hn, j, by rw [if_pos (le_of_max_le_right hn)]; exact hj, hx⟩
    · intro h N
      obtain ⟨n, hn, j, hj, hx⟩ := h N
      by_cases hh : n₀ ≤ n
      · rw [if_pos hh] at hj; exact ⟨n, hn, j, hj, hx⟩
      · rw [if_neg hh] at hj; simp at hj
  have hc' : ∀ n, ((c' n).card : ℝ) ≤ (2 : ℝ) ^ (b * n) := by
    intro n; simp only [c']
    split_ifs with h
    · exact hc n h
    · simp; positivity
  rw [heq, limsupSet_eq_visits]
  apply le_of_forall_gt
  intro e he
  -- pick b' with b < b' and ofReal b' < e
  obtain ⟨b', hbb', hb'e⟩ : ∃ b' : ℝ≥0, ENNReal.ofReal b < b' ∧ (b' : ℝ≥0∞) < e :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hb'pos : b < (b' : ℝ) := by
    have := hbb'
    rw [ENNReal.ofReal_lt_iff_lt_toReal hb (by simp)] at this
    simpa using this
  refine lt_of_le_of_lt ?_ hb'e
  apply dimH_le_of_hausdorffMeasure_ne_top
  apply ne_of_lt
  rw [Erdos1154.visits_null (fun n (j : {j // j ∈ c' n}) => cell n j)
    (fun n => (2⁻¹ : ℝ≥0∞) ^ n)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num)))
    (fun _ _ h => pow_le_pow_of_le_one (by simp) (ENNReal.inv_le_one.mpr (by norm_num)) h)
    (fun n j => hdiam n j) b' ?_]
  · exact ENNReal.zero_lt_top
  · have hr : (2 : ℝ≥0∞) ^ (b - (b' : ℝ)) < 1 :=
      ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hsum := ENNReal.tsum_le_tsum (fun n => level_cost b b' (lt_of_le_of_lt hb hb'pos) n
      (c' n) (cell n) (hdiam n) (hc' n))
    refine ne_top_of_le_ne_top ?_ hsum
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr).ne'

end Upper

/-! ## First half of Lemma 3: small dimension gives a code -/

section Lower

variable {X κ : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Choice of a level for a set of diameter `δ ≤ 2^{-(k+1)}`. -/
theorem level_choice (b : ℝ) (hb : 0 < b) (k : ℕ) (δ : ℝ≥0∞)
    (hδ : δ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) (τ : ℝ≥0∞) (hτ : 0 < τ) :
    ∃ m, k + 1 ≤ m ∧ δ ≤ (2⁻¹ : ℝ≥0∞) ^ m ∧
      ((2⁻¹ : ℝ≥0∞) ^ m) ^ b ≤ 2 ^ b * δ ^ b + τ := by
  have hlt : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  by_cases h0 : δ = 0
  · -- tiny cells
    have ht : Tendsto (fun m : ℕ => ((2⁻¹ : ℝ≥0∞) ^ m) ^ b) atTop (𝓝 0) := by
      have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
      have hc : Tendsto (fun x : ℝ≥0∞ => x ^ b) (𝓝 0) (𝓝 0) := by
        have := ENNReal.continuous_rpow_const (y := b) |>.tendsto 0
        simpa [ENNReal.zero_rpow_of_pos hb] using this
      exact hc.comp this
    obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds hτ)).exists_forall_of_atTop
    refine ⟨max M (k + 1), le_max_right _ _, by simp [h0], ?_⟩
    exact (hM _ (le_max_left _ _)).le.trans le_add_self
  · -- the largest level with δ ≤ 2^{-m}
    have hex : ∃ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m < δ := by
      have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
      exact (this.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr h0))).exists
    classical
    let m₁ := Nat.find hex
    have hm₁ : (2⁻¹ : ℝ≥0∞) ^ m₁ < δ := Nat.find_spec hex
    have hk : k + 1 < m₁ := by
      by_contra hc
      push Not at hc
      have : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ m₁ :=
        pow_le_pow_of_le_one (by simp) hlt.le hc
      exact absurd (hm₁.trans_le hδ) (not_lt.mpr this)
    have hprev : δ ≤ (2⁻¹ : ℝ≥0∞) ^ (m₁ - 1) := by
      have := Nat.find_min hex (show m₁ - 1 < m₁ by omega)
      exact not_lt.mp this
    refine ⟨m₁ - 1, by omega, hprev, ?_⟩
    have h2 : (2⁻¹ : ℝ≥0∞) ^ (m₁ - 1) ≤ 2 * δ := by
      have : (2⁻¹ : ℝ≥0∞) ^ (m₁ - 1) = 2 * (2⁻¹ : ℝ≥0∞) ^ m₁ := by
        obtain ⟨p, hp⟩ : ∃ p, m₁ = p + 1 := ⟨m₁ - 1, by omega⟩
        rw [hp, Nat.add_sub_cancel, pow_succ]
        calc (2⁻¹ : ℝ≥0∞) ^ p = 2⁻¹ ^ p * (2⁻¹ * 2) := by
              rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          _ = 2 * (2⁻¹ ^ p * 2⁻¹) := by ring
      rw [this]; gcongr
    calc ((2⁻¹ : ℝ≥0∞) ^ (m₁ - 1)) ^ b ≤ (2 * δ) ^ b := ENNReal.rpow_le_rpow h2 hb.le
      _ = 2 ^ b * δ ^ b := ENNReal.mul_rpow_of_nonneg _ _ hb.le
      _ ≤ 2 ^ b * δ ^ b + τ := le_self_add

/-- Real-to-extended conversion of the exponent bound. -/
theorem card_le_of_cost (b : ℝ) (m : ℕ) (n : ℕ)
    (h : (n : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ b ≤ 1) : (n : ℝ) ≤ (2 : ℝ) ^ (b * m) := by
  have hw : ((2⁻¹ : ℝ≥0∞) ^ m) ^ b = ((2 : ℝ≥0∞) ^ (b * m))⁻¹ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.inv_rpow, mul_comm]
  rw [hw] at h
  have h2 : (n : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (b * m) := by
    have := ENNReal.le_inv_iff_mul_le.mpr h
    rwa [inv_inv] at this
  have e : (2 : ℝ≥0∞) ^ (b * m) = ENNReal.ofReal ((2 : ℝ) ^ (b * m)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]; simp
  rw [e, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  exact h2

/-- Abstract form of the first half of Lemma 3. -/
theorem code_of_measure_zero (cell : ℕ → κ → Set X) (K : ℕ)
    (cover : ∀ m (s : Set X), s.Nonempty → ediam s ≤ (2⁻¹ : ℝ≥0∞) ^ m →
      ∃ F : Finset κ, F.card ≤ K ∧ s ⊆ ⋃ j ∈ F, cell m j)
    (s : Set X) (b : ℝ≥0) (hb : 0 < b) (h0 : μH[b] s = 0) :
    ∃ c : ℕ → Finset κ, (∀ n, ((c n).card : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * n)) ∧
      s ⊆ limsupSet cell c := by
  classical
  have hbr : (0 : ℝ) < b := hb
  -- the constant per covering set
  set A : ℝ≥0∞ := (K : ℝ≥0∞) * (2 ^ (b : ℝ) + 1) + 1 with hA
  have hA0 : A ≠ 0 := by simp [hA]
  have hAt : A ≠ ⊤ := by
    simp only [hA]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.rpow_ne_top_of_nonneg hbr.le (by simp), by simp⟩), by simp⟩
  let η : ℕ → ℝ≥0∞ := fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 1) / A
  have hη : ∀ k, 0 < η k := fun k =>
    ENNReal.div_pos (pow_ne_zero _ (by simp)) hAt
  -- covers from the vanishing measure
  have hcov : ∀ k, ∃ t : ℕ → Set X, s ⊆ ⋃ n, t n ∧
      (∀ n, ediam (t n) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) ∧
      ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ (b : ℝ) < η k := by
    intro k
    have h := h0
    rw [Measure.hausdorffMeasure_apply] at h
    have hr : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      apply ENNReal.pow_pos; simp
    have h1 := (iSup_eq_bot.mp (iSup_eq_bot.mp h ((2⁻¹ : ℝ≥0∞) ^ (k + 1)))) hr
    have h2 : ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)),
        ∑' n, ⨆ (_ : (t n).Nonempty), ediam (t n) ^ (b : ℝ) < η k := by
      rw [show (⊥ : ℝ≥0∞) = 0 from rfl] at h1; rw [h1]; exact hη k
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp h2
    obtain ⟨hs, ht⟩ := iInf_lt_iff.mp ht
    obtain ⟨hd, ht⟩ := iInf_lt_iff.mp ht
    exact ⟨t, hs, hd, ht⟩
  choose t hts htd htc using hcov
  -- levels and cells for each covering set
  have hlev : ∀ k n, ∃ m, k + 1 ≤ m ∧ ∃ F : Finset κ, F.card ≤ K ∧
      t k n ⊆ (⋃ j ∈ F, cell m j) ∧
      (F.card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≤
        K * (2 ^ (b : ℝ) * (⨆ (_ : (t k n).Nonempty), ediam (t k n) ^ (b : ℝ)) +
          η k * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) := by
    intro k n
    by_cases hne : (t k n).Nonempty
    · have hτ : 0 < η k * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
        ENNReal.mul_pos (hη k).ne' (pow_ne_zero _ (by simp))
      obtain ⟨m, hm, hδ, hcost⟩ := level_choice b hbr k (ediam (t k n)) (htd k n) _ hτ
      obtain ⟨F, hF, hsub⟩ := cover m (t k n) hne hδ
      refine ⟨m, hm, F, hF, hsub, ?_⟩
      rw [iSup_pos hne]
      calc (F.card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ)
          ≤ K * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) := by gcongr
        _ ≤ _ := by gcongr
    · refine ⟨k + 1, le_rfl, ∅, by simp, ?_, by simp⟩
      rw [not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _
  choose lev hlevk F hFK hFsub hFcost using hlev
  -- total cost
  have htotal : ∑' p : ℕ × ℕ, ((F p.1 p.2).card : ℝ≥0∞) *
      ((2⁻¹ : ℝ≥0∞) ^ lev p.1 p.2) ^ (b : ℝ) ≤ 1 := by
    rw [ENNReal.tsum_prod (f := fun k n => ((F k n).card : ℝ≥0∞) *
      ((2⁻¹ : ℝ≥0∞) ^ lev k n) ^ (b : ℝ))]
    calc ∑' k, ∑' n, ((F k n).card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ lev k n) ^ (b : ℝ)
        ≤ ∑' k, ∑' n, (K * (2 ^ (b : ℝ) *
            (⨆ (_ : (t k n).Nonempty), ediam (t k n) ^ (b : ℝ)) +
          η k * (2⁻¹ : ℝ≥0∞) ^ (n + 1))) :=
          ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun n => hFcost k n
      _ ≤ ∑' k, A * η k := by
          apply ENNReal.tsum_le_tsum; intro k
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
          have hg : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
            simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
          rw [hg, mul_one]
          calc (K : ℝ≥0∞) * ((2 ^ (b : ℝ) *
                ∑' n, ⨆ (_ : (t k n).Nonempty), ediam (t k n) ^ (b : ℝ)) + η k)
              ≤ K * (2 ^ (b : ℝ) * η k + η k) := by gcongr; exact (htc k).le
            _ = K * (2 ^ (b : ℝ) + 1) * η k := by ring
            _ ≤ A * η k := by rw [hA]; gcongr; exact le_self_add
      _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
          congr 1; ext k; exact ENNReal.mul_div_cancel hA0 hAt
      _ = 1 := by
          simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  -- the cells at a given level
  let Sm : ℕ → Set κ := fun m => {j | ∃ p : ℕ × ℕ, lev p.1 p.2 = m ∧ j ∈ F p.1 p.2}
  have hfin : ∀ m (G : Finset κ), (↑G ⊆ Sm m) →
      (G.card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≤ 1 := by
    intro m G hG
    set w : ℝ≥0∞ := ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ)
    let ind : (ℕ × ℕ) → κ → ℝ≥0∞ := fun p j =>
      if lev p.1 p.2 = m ∧ j ∈ F p.1 p.2 then w else 0
    calc (G.card : ℝ≥0∞) * w = ∑ j ∈ G, w := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, ∑' p, ind p j := by
          apply Finset.sum_le_sum; intro j hj
          obtain ⟨p, hp1, hp2⟩ := hG hj
          calc w = ind p j := by simp [ind, hp1, hp2]
            _ ≤ ∑' p, ind p j := ENNReal.le_tsum (f := fun p => ind p j) p
      _ = ∑' p, ∑ j ∈ G, ind p j := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      _ ≤ ∑' p : ℕ × ℕ, ((F p.1 p.2).card : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ lev p.1 p.2) ^ (b : ℝ) := by
          apply ENNReal.tsum_le_tsum; intro p
          by_cases hp : lev p.1 p.2 = m
          · calc ∑ j ∈ G, ind p j ≤ ∑ j ∈ F p.1 p.2, w := by
                  rw [← Finset.sum_filter_add_sum_filter_not G (fun j => j ∈ F p.1 p.2)]
                  have h2 : ∑ j ∈ G.filter (fun j => j ∉ F p.1 p.2), ind p j = 0 := by
                    apply Finset.sum_eq_zero; intro j hj
                    simp only [Finset.mem_filter] at hj; simp [ind, hj.2]
                  rw [h2, add_zero]
                  calc ∑ j ∈ G.filter (fun j => j ∈ F p.1 p.2), ind p j
                      = ∑ j ∈ G.filter (fun j => j ∈ F p.1 p.2), w := by
                        apply Finset.sum_congr rfl; intro j hj
                        simp only [Finset.mem_filter] at hj; simp [ind, hj.2, hp]
                    _ ≤ ∑ j ∈ F p.1 p.2, w := by
                        apply Finset.sum_le_sum_of_subset
                        intro j hj; exact (Finset.mem_filter.mp hj).2
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hp]
          · have : ∑ j ∈ G, ind p j = 0 := by
              apply Finset.sum_eq_zero; intro j _; simp [ind, hp]
            rw [this]; simp
      _ ≤ 1 := htotal
  have hwpos : ∀ m : ℕ, ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≠ 0 := by
    intro m; apply (ENNReal.rpow_pos (ENNReal.pow_pos (by simp) m) (by simp)).ne'
  have hwtop : ∀ m : ℕ, ((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ) ≠ ⊤ := by
    intro m; exact ENNReal.rpow_ne_top_of_nonneg hbr.le (by simp)
  have hSfin : ∀ m, (Sm m).Finite := by
    intro m
    by_contra hinf
    -- a finite subset of size exceeding the budget
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr (hwpos m))
    obtain ⟨G, hG, hGc⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have h1 := hfin m G hG
    rw [hGc] at h1
    have : (N : ℝ≥0∞) ≤ (((2⁻¹ : ℝ≥0∞) ^ m) ^ (b : ℝ))⁻¹ :=
      (ENNReal.le_inv_iff_mul_le).mpr h1
    exact absurd hN (not_lt.mpr this)
  refine ⟨fun m => (hSfin m).toFinset, ?_, ?_⟩
  · intro m
    apply card_le_of_cost
    apply hfin m
    simp
  · intro x hx N
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hts N hx)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hFsub N n hn)
    refine ⟨lev N n, by have := hlevk N n; omega, j, ?_, hxj⟩
    simp only [Set.Finite.mem_toFinset]
    exact ⟨(N, n), rfl, hj⟩

end Lower

/-- **Lemma 3, first half (line).** -/
theorem code_of_dimH_lt_line (s : Set ℝ) (b : ℝ) (hb : 0 < b) (h : dimH s < ENNReal.ofReal b) :
    ∃ c : LineCode, HasExponent c b ∧ s ⊆ limsupSet cell1 c := by
  let b' : ℝ≥0 := ⟨b, hb.le⟩
  have h' : dimH s < (b' : ℝ≥0∞) := by
    rwa [ENNReal.ofReal_eq_coe_nnreal hb.le] at h
  obtain ⟨c, hc, hs⟩ := code_of_measure_zero cell1 3 cover1 s b' hb
    (hausdorffMeasure_of_dimH_lt h')
  exact ⟨c, fun n _ => hc n, hs⟩

/-- **Lemma 3, first half (plane).** -/
theorem code_of_dimH_lt_plane (s : Set (ℝ × ℝ)) (b : ℝ) (hb : 0 < b)
    (h : dimH s < ENNReal.ofReal b) :
    ∃ c : PlaneCode, HasExponent c b ∧ s ⊆ limsupSet cell2 c := by
  let b' : ℝ≥0 := ⟨b, hb.le⟩
  have h' : dimH s < (b' : ℝ≥0∞) := by
    rwa [ENNReal.ofReal_eq_coe_nnreal hb.le] at h
  obtain ⟨c, hc, hs⟩ := code_of_measure_zero cell2 9 cover2 s b' hb
    (hausdorffMeasure_of_dimH_lt h')
  exact ⟨c, fun n _ => hc n, hs⟩

/-- **Lemma 3, second half (line).** -/
theorem dimH_line_code_le (c : LineCode) (b : ℝ) (hb : 0 ≤ b) (hc : HasExponent c b) :
    dimH (limsupSet cell1 c) ≤ ENNReal.ofReal b :=
  dimH_limsup_le cell1 (fun n j => (ediam_cell1 n j).le) c b hb 1 hc

/-- **Lemma 3, second half (plane).** -/
theorem dimH_plane_code_le (c : PlaneCode) (b : ℝ) (hb : 0 ≤ b) (hc : HasExponent c b) :
    dimH (limsupSet cell2 c) ≤ ENNReal.ofReal b :=
  dimH_limsup_le cell2 ediam_cell2 c b hb 1 hc

/-! ## Slalom sets have dimension zero -/

/-- A slalom: at each level `k` a set of words (naturals `< 2^{N_k}`), here
only the size bound `|S_k| ≤ 2^{B_k}` matters. -/
def IsSlalom (S : ℕ → Finset ℕ) : Prop := ∀ k, (S k).card ≤ 2 ^ Bk k

/-- The closed dyadic interval of a word `w` of length `N_k`. -/
def wordCell (k w : ℕ) : Set ℝ := cell1 (Nk k) w

/-- `Z(S)`: the limsup of the closed dyadic intervals of the words in `S_k`. -/
def Zset (S : ℕ → Finset ℕ) : Set ℝ :=
  {x | ∀ K, ∃ k ≥ K, ∃ w ∈ S k, x ∈ wordCell k w}

theorem Nk_strictMono : StrictMono Nk := by
  apply strictMono_nat_of_lt_succ
  intro k
  show 2 ^ ex k < 2 ^ (2 ^ ex k)
  exact Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self

theorem slalom_dimH_zero (S : ℕ → Finset ℕ) (hS : IsSlalom S) : dimH (Zset S) = 0 := by
  classical
  -- code on levels `N_k`
  let c : LineCode := fun n =>
    if h : ∃ k, Nk k = n then (S (Nat.find h)).image (fun w : ℕ => (w : ℤ)) else ∅
  have hsub : Zset S ⊆ limsupSet cell1 c := by
    intro x hx N
    obtain ⟨k, hk, w, hw, hxw⟩ := hx N
    have hkN : N ≤ Nk k := hk.trans (Nk_strictMono.id_le k)
    refine ⟨Nk k, hkN, (w : ℤ), ?_, hxw⟩
    have h : ∃ k', Nk k' = Nk k := ⟨k, rfl⟩
    simp only [c, dif_pos h]
    have : Nat.find h = k := Nk_strictMono.injective (Nat.find_spec h)
    rw [this]; exact Finset.mem_image_of_mem _ hw
  apply le_antisymm _ (by simp)
  apply le_of_forall_gt
  intro e he
  obtain ⟨b, hb0, hbe⟩ : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b < e := by
    obtain ⟨b, hb, hbe⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
    refine ⟨b, ?_, by simpa using hbe⟩
    have := hb; simpa using this
  refine lt_of_le_of_lt ((dimH_mono hsub).trans ?_) hbe
  -- eventually `2^{B_k} ≤ 2^{b N_k}`
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / b)
  apply dimH_limsup_le cell1 (fun n j => (ediam_cell1 n j).le) c b hb0.le (Nk K0)
  intro n hn
  simp only [c]
  split_ifs with h
  · set k := Nat.find h
    have hk : Nk k = n := Nat.find_spec h
    have hkK : K0 ≤ k := by
      by_contra hlt; push Not at hlt
      have := Nk_strictMono hlt; omega
    calc (((S k).image (fun w : ℕ => (w : ℤ))).card : ℝ) ≤ (S k).card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ (2 : ℝ) ^ (Bk k : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hS k
      _ ≤ (2 : ℝ) ^ (b * n) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [← hk, ← Bk_sq k]; push_cast
          have h1 : (1 : ℝ) ≤ b * Bk k := by
            have hB : (K0 : ℝ) ≤ Bk k := by exact_mod_cast hkK.trans (le_Bk k)
            have := (div_lt_iff₀ hb0).mp hK0
            nlinarith
          have hB0 : (0 : ℝ) ≤ Bk k := by positivity
          nlinarith
  · simp; positivity

/-- Integer translates of a slalom set still form a zero-dimensional set. -/
theorem translates_dimH_zero (S : ℕ → Finset ℕ) (hS : IsSlalom S) :
    dimH (⋃ z : ℤ, (fun x => (z : ℝ) + x) '' Zset S) = 0 := by
  rw [dimH_iUnion]
  apply le_antisymm _ (by simp)
  apply iSup_le; intro z
  have iso : Isometry (fun x : ℝ => (z : ℝ) + x) := isometry_add_left _
  rw [iso.dimH_image, slalom_dimH_zero S hS]

end

end E1154
