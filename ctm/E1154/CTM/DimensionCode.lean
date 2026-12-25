import Mathlib
import E1154.Codes

/-!
# Code dimension relative to a family of available codes (WP1, S11)

`codeDim avail S` is the infimum of the rationals `b > 0` such that some *available* dyadic
line code of exponent `b` covers `S` (every point of `S` lies in its limsup set). With every
code available it is Mathlib's `dimH` (`codeDim_univ`): this is Lemma 3 of the paper, proved
in `E1154.Codes` (`code_of_dimH_lt_line`, `dimH_line_code_le`). In a countable transitive
model `N` the available codes are those belonging to `N`; this gives `codeDimIn N`
(`E1154.CTM.Reals`), the internal Hausdorff dimension of the internal-model statement.

The plane version `codeDim2` uses plane codes and closed dyadic squares.

**Search record (25 Dec 2026).** Mathlib (`fc4f59e`, `d747d52`): `dimH`, `dimH_mono`,
`hausdorffMeasure_of_dimH_lt`; nothing on dimension through codes. DRMacIver/topology-by-example
@`bc1c08a`: `dimH` only in statements of open problems. The dyadic-code lemmas are ours
(`E1154.Codes`, also in `Javilop/lean-forcing-toolkit`, `ForcingToolkitCTM.Hausdorff.DyadicCode`).
`gh search code --language lean`: "codeDim", "dimension through codes", "dimH infimum exponent
code" give nothing.
-/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace E1154.CTM

open E1154

noncomputable section

/-- Code dimension of a set of reals, relative to the available line codes. -/
def codeDim (avail : LineCode → Prop) (S : Set ℝ) : ℝ≥0∞ :=
  ⨅ (b : ℚ) (_ : 0 < b) (_ : ∃ c, avail c ∧ HasExponent c b ∧ S ⊆ limsupSet cell1 c),
    ENNReal.ofReal b

/-- Code dimension of a set of points of the plane, relative to the available plane codes. -/
def codeDim2 (avail : PlaneCode → Prop) (Y : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨅ (b : ℚ) (_ : 0 < b) (_ : ∃ c, avail c ∧ HasExponent c b ∧ Y ⊆ limsupSet cell2 c),
    ENNReal.ofReal b

section Line

variable {avail avail' : LineCode → Prop} {S T : Set ℝ}

theorem codeDim_le_of_code {b : ℚ} (hb : 0 < b) {c : LineCode} (hc : avail c)
    (he : HasExponent c b) (hS : S ⊆ limsupSet cell1 c) : codeDim avail S ≤ ENNReal.ofReal b :=
  iInf₂_le_of_le b hb (iInf_le_of_le ⟨c, hc, he, hS⟩ le_rfl)

/-- `codeDim < d` is witnessed by one available code of a rational exponent `< d`. -/
theorem codeDim_lt_iff {d : ℝ≥0∞} : codeDim avail S < d ↔
    ∃ b : ℚ, 0 < b ∧ ENNReal.ofReal b < d ∧
      ∃ c, avail c ∧ HasExponent c b ∧ S ⊆ limsupSet cell1 c := by
  unfold codeDim
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨b, hb, hc, h⟩
    exact ⟨b, hb, h, hc⟩
  · rintro ⟨b, hb, h, hc⟩
    exact ⟨b, hb, hc, h⟩

/-- Monotone in the set. -/
theorem codeDim_mono (h : S ⊆ T) : codeDim avail S ≤ codeDim avail T := by
  unfold codeDim
  refine iInf₂_mono fun b _ => iInf_mono' fun ⟨c, hc, he, hT⟩ => ⟨⟨c, hc, he, h.trans hT⟩, le_rfl⟩

/-- Antitone in the family of available codes. -/
theorem codeDim_anti (h : ∀ c, avail c → avail' c) : codeDim avail' S ≤ codeDim avail S := by
  unfold codeDim
  refine iInf₂_mono fun b _ => iInf_mono' fun ⟨c, hc, he, hS⟩ => ⟨⟨c, h c hc, he, hS⟩, le_rfl⟩

/-- The code dimension bounds the Hausdorff dimension from above, whatever codes are
available. -/
theorem dimH_le_codeDim : dimH S ≤ codeDim avail S := by
  unfold codeDim
  refine le_iInf₂ fun b hb => le_iInf fun ⟨c, _, he, hS⟩ => ?_
  exact (dimH_mono hS).trans (dimH_line_code_le c b (by exact_mod_cast hb.le) he)

/-- **Faithfulness.** With every code available, the code dimension is `dimH`. -/
theorem codeDim_univ (S : Set ℝ) : codeDim (fun _ => True) S = dimH S := by
  refine le_antisymm ?_ dimH_le_codeDim
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp he
  change dimH S < ENNReal.ofReal q at hq1
  change ENNReal.ofReal q < e at hq2
  have hqpos : (0 : ℝ) < q := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hq1
    exact absurd hq1 (not_lt.mpr bot_le)
  obtain ⟨c, hc, hS⟩ := code_of_dimH_lt_line S q hqpos hq1
  exact (codeDim_le_of_code (by exact_mod_cast hqpos) trivial hc hS).trans hq2.le

end Line

section Plane

variable {avail avail' : PlaneCode → Prop} {Y Z : Set (ℝ × ℝ)}

theorem codeDim2_le_of_code {b : ℚ} (hb : 0 < b) {c : PlaneCode} (hc : avail c)
    (he : HasExponent c b) (hY : Y ⊆ limsupSet cell2 c) : codeDim2 avail Y ≤ ENNReal.ofReal b :=
  iInf₂_le_of_le b hb (iInf_le_of_le ⟨c, hc, he, hY⟩ le_rfl)

theorem codeDim2_lt_iff {d : ℝ≥0∞} : codeDim2 avail Y < d ↔
    ∃ b : ℚ, 0 < b ∧ ENNReal.ofReal b < d ∧
      ∃ c, avail c ∧ HasExponent c b ∧ Y ⊆ limsupSet cell2 c := by
  unfold codeDim2
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨b, hb, hc, h⟩
    exact ⟨b, hb, h, hc⟩
  · rintro ⟨b, hb, h, hc⟩
    exact ⟨b, hb, hc, h⟩

theorem codeDim2_mono (h : Y ⊆ Z) : codeDim2 avail Y ≤ codeDim2 avail Z := by
  unfold codeDim2
  refine iInf₂_mono fun b _ => iInf_mono' fun ⟨c, hc, he, hZ⟩ => ⟨⟨c, hc, he, h.trans hZ⟩, le_rfl⟩

theorem codeDim2_anti (h : ∀ c, avail c → avail' c) : codeDim2 avail' Y ≤ codeDim2 avail Y := by
  unfold codeDim2
  refine iInf₂_mono fun b _ => iInf_mono' fun ⟨c, hc, he, hY⟩ => ⟨⟨c, h c hc, he, hY⟩, le_rfl⟩

theorem dimH_le_codeDim2 : dimH Y ≤ codeDim2 avail Y := by
  unfold codeDim2
  refine le_iInf₂ fun b hb => le_iInf fun ⟨c, _, he, hY⟩ => ?_
  exact (dimH_mono hY).trans (dimH_plane_code_le c b (by exact_mod_cast hb.le) he)

/-- **Faithfulness** in the plane. -/
theorem codeDim2_univ (Y : Set (ℝ × ℝ)) : codeDim2 (fun _ => True) Y = dimH Y := by
  refine le_antisymm ?_ dimH_le_codeDim2
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp he
  change dimH Y < ENNReal.ofReal q at hq1
  change ENNReal.ofReal q < e at hq2
  have hqpos : (0 : ℝ) < q := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hq1
    exact absurd hq1 (not_lt.mpr bot_le)
  obtain ⟨c, hc, hY⟩ := code_of_dimH_lt_plane Y q hqpos hq1
  exact (codeDim2_le_of_code (by exact_mod_cast hqpos) trivial hc hY).trans hq2.le

end Plane

/-! ## Full codes: the bounds `codeDim ≤ 1` and `codeDim2 ≤ 2` -/

/-- The full line code from level `n0` on: every dyadic interval of level `n` in `[-n, n]`. -/
def fullCode (n0 : ℕ) : LineCode := fun n =>
  if n0 ≤ n then Finset.Icc (-((n : ℤ) * 2 ^ n)) ((n : ℤ) * 2 ^ n) else ∅

/-- The full plane code from level `n0` on. -/
def fullCode2 (n0 : ℕ) : PlaneCode := fun n => fullCode n0 n ×ˢ fullCode n0 n

/-- Linear growth is eventually below exponential growth of any positive rate. -/
theorem exists_linear_le_rpow {a : ℝ} (ha : 0 < a) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → (2 * n + 1 : ℝ) ≤ (2 : ℝ) ^ (a * n) := by
  set c := a * Real.log 2 with hc
  have hc0 : 0 < c := mul_pos ha (Real.log_pos (by norm_num))
  refine ⟨⌈6 / c ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn6 : 6 / c ^ 2 ≤ n := by
    have := Nat.le_ceil (6 / c ^ 2)
    have h2 : ((⌈6 / c ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (show ⌈6 / c ^ 2⌉₊ ≤ n by omega)
    linarith
  have hexp : (2 : ℝ) ^ (a * n) = Real.exp (c * n) := by
    rw [Real.rpow_def_of_pos (by norm_num), hc]
    ring_nf
  rw [hexp]
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c * n by positivity)
  have h6 : 6 ≤ c ^ 2 * n := by
    rw [div_le_iff₀ (by positivity)] at hn6
    linarith
  nlinarith

theorem card_fullCode (n0 n : ℕ) (h : n0 ≤ n) :
    ((fullCode n0 n).card : ℝ) = 2 * n * 2 ^ n + 1 := by
  simp only [fullCode, if_pos h, Int.card_Icc]
  have : ((n : ℤ) * 2 ^ n + 1 - -((n : ℤ) * 2 ^ n)).toNat = 2 * n * 2 ^ n + 1 := by
    have h' : ((n : ℤ) * 2 ^ n + 1 - -((n : ℤ) * 2 ^ n)) = ((2 * n * 2 ^ n + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', Int.toNat_natCast]
  rw [this]
  push_cast
  ring

theorem exists_fullCode_exp {b : ℝ} (hb : 1 < b) : ∃ n0, HasExponent (fullCode n0) b := by
  obtain ⟨n0, hn0⟩ := exists_linear_le_rpow (sub_pos.mpr hb)
  refine ⟨n0, fun n _ => ?_⟩
  by_cases h : n0 ≤ n
  · rw [card_fullCode n0 n h]
    have h1 := hn0 n h
    have h2 : (2 : ℝ) ^ (b * n) = 2 ^ ((b - 1) * n) * 2 ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      ring_nf
    rw [h2]
    have h3 : (0 : ℝ) < 2 ^ n := by positivity
    have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right h1 h3.le
    nlinarith
  · simp only [fullCode, if_neg h, Finset.card_empty, Nat.cast_zero]
    positivity

theorem exists_fullCode2_exp {b : ℝ} (hb : 2 < b) : ∃ n0, HasExponent (fullCode2 n0) b := by
  obtain ⟨n0, hn0⟩ := exists_fullCode_exp (show 1 < b / 2 by linarith)
  refine ⟨n0, fun n hn => ?_⟩
  simp only [fullCode2, Finset.card_product, Nat.cast_mul]
  have h := hn0 n hn
  have h2 : (2 : ℝ) ^ (b * n) = 2 ^ (b / 2 * n) * 2 ^ (b / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  rw [h2]
  exact mul_le_mul h h (by positivity) (by positivity)

/-- Every real lies in the limsup set of every full code. -/
theorem mem_limsupSet_fullCode (n0 : ℕ) (x : ℝ) : x ∈ limsupSet cell1 (fullCode n0) := by
  intro M
  obtain ⟨m, hm⟩ := exists_nat_ge (|x| + 1)
  set n := max (max M n0) m
  refine ⟨n, le_max_of_le_left (le_max_left _ _), ⌊x * 2 ^ n⌋, ?_, ?_⟩
  · have hn0 : n0 ≤ n := le_max_of_le_left (le_max_right _ _)
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
    simp only [fullCode, if_pos hn0, Finset.mem_Icc]
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hx1 : |x| + 1 ≤ n := hm.trans hmn
    have hf1 : (⌊x * 2 ^ n⌋ : ℝ) ≤ x * 2 ^ n := Int.floor_le _
    have hf2 : x * 2 ^ n - 1 < ⌊x * 2 ^ n⌋ := by linarith [Int.lt_floor_add_one (x * 2 ^ n)]
    have hax := abs_le.mp (le_refl |x|)
    have h1n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    constructor
    · have : (-((n : ℤ) * 2 ^ n) : ℝ) ≤ ⌊x * 2 ^ n⌋ := by
        push_cast
        nlinarith [abs_nonneg x]
      exact_mod_cast this
    · have : (⌊x * 2 ^ n⌋ : ℝ) ≤ ((n : ℤ) * 2 ^ n : ℤ) := by
        push_cast
        nlinarith [abs_nonneg x]
      exact_mod_cast this
  · simp only [cell1, Set.mem_Icc]
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    constructor
    · rw [div_le_iff₀ h2]; exact Int.floor_le _
    · rw [le_div_iff₀ h2]; exact (Int.lt_floor_add_one _).le

theorem mem_limsupSet_fullCode2 (n0 : ℕ) (p : ℝ × ℝ) : p ∈ limsupSet cell2 (fullCode2 n0) := by
  intro M
  -- a common level for both coordinates: take the level given for the first coordinate
  -- above the one for the second
  obtain ⟨m, hm⟩ := exists_nat_ge (max |p.1| |p.2| + 1)
  set n := max (max M n0) m
  have h1 := mem_limsupSet_fullCode n0 p.1
  have hn0 : n0 ≤ n := le_max_of_le_left (le_max_right _ _)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
  have key : ∀ x : ℝ, |x| + 1 ≤ n → ⌊x * 2 ^ n⌋ ∈ fullCode n0 n ∧ x ∈ cell1 n ⌊x * 2 ^ n⌋ := by
    intro x hx1
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hf1 : (⌊x * 2 ^ n⌋ : ℝ) ≤ x * 2 ^ n := Int.floor_le _
    have hf2 : x * 2 ^ n - 1 < ⌊x * 2 ^ n⌋ := by linarith [Int.lt_floor_add_one (x * 2 ^ n)]
    have hax := abs_le.mp (le_refl |x|)
    have h1n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    refine ⟨?_, ?_⟩
    · simp only [fullCode, if_pos hn0, Finset.mem_Icc]
      constructor
      · have : (-((n : ℤ) * 2 ^ n) : ℝ) ≤ ⌊x * 2 ^ n⌋ := by
          push_cast
          nlinarith [abs_nonneg x]
        exact_mod_cast this
      · have : (⌊x * 2 ^ n⌋ : ℝ) ≤ ((n : ℤ) * 2 ^ n : ℤ) := by
          push_cast
          nlinarith [abs_nonneg x]
        exact_mod_cast this
    · simp only [cell1, Set.mem_Icc]
      constructor
      · rw [div_le_iff₀ h2]; exact Int.floor_le _
      · rw [le_div_iff₀ h2]; exact (Int.lt_floor_add_one _).le
  have hx := key p.1 (by linarith [le_max_left |p.1| |p.2|, hm.trans hmn])
  have hy := key p.2 (by linarith [le_max_right |p.1| |p.2|, hm.trans hmn])
  refine ⟨n, le_max_of_le_left (le_max_left _ _), (⌊p.1 * 2 ^ n⌋, ⌊p.2 * 2 ^ n⌋),
    Finset.mem_product.mpr ⟨hx.1, hy.1⟩, ?_⟩
  exact ⟨hx.2, hy.2⟩

/-- If every full code is available, the code dimension is at most `1`. -/
theorem codeDim_le_one {avail : LineCode → Prop} (h : ∀ n0, avail (fullCode n0)) (S : Set ℝ) :
    codeDim avail S ≤ 1 := by
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp he
  change ENNReal.ofReal 1 < ENNReal.ofReal q at hq1
  change ENNReal.ofReal q < e at hq2
  have hq : (1 : ℝ) < q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp hq1
  obtain ⟨n0, hn0⟩ := exists_fullCode_exp hq
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (zero_lt_one.trans hq)
  exact (codeDim_le_of_code hqpos (h n0) hn0 fun x _ => mem_limsupSet_fullCode n0 x).trans
    hq2.le

/-- If every full plane code is available, the plane code dimension is at most `2`. -/
theorem codeDim2_le_two {avail : PlaneCode → Prop} (h : ∀ n0, avail (fullCode2 n0))
    (Y : Set (ℝ × ℝ)) : codeDim2 avail Y ≤ 2 := by
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp he
  change ENNReal.ofReal 2 < ENNReal.ofReal q at hq1
  change ENNReal.ofReal q < e at hq2
  have hq : (2 : ℝ) < q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_two).mp hq1
  obtain ⟨n0, hn0⟩ := exists_fullCode2_exp hq
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (zero_lt_two.trans hq)
  exact (codeDim2_le_of_code hqpos (h n0) hn0 fun p _ => mem_limsupSet_fullCode2 n0 p).trans
    hq2.le

/-! ## Projections: `codeDim S ≤ codeDim2 (S × S)` -/

/-- The first projection of a plane code. -/
def projCode (e : PlaneCode) : LineCode := fun n => (e n).image Prod.fst

theorem projCode_exp {e : PlaneCode} {b : ℝ} (he : HasExponent e b) : HasExponent (projCode e) b :=
  fun n hn => le_trans (by exact_mod_cast Finset.card_image_le) (he n hn)

theorem subset_limsupSet_projCode {e : PlaneCode} {S : Set ℝ} (hS : S.Nonempty)
    (he : S ×ˢ S ⊆ limsupSet cell2 e) : S ⊆ limsupSet cell1 (projCode e) := by
  obtain ⟨x0, hx0⟩ := hS
  intro x hx M
  obtain ⟨n, hn, j, hj, hxj⟩ := he (Set.mk_mem_prod hx hx0) M
  exact ⟨n, hn, j.1, Finset.mem_image_of_mem _ hj, hxj.1⟩

/-- If the projections of available plane codes are available line codes, the code dimension
of a nonempty set is at most the plane code dimension of its square. -/
theorem codeDim_le_codeDim2_sq {availL : LineCode → Prop} {availP : PlaneCode → Prop}
    (hproj : ∀ e, availP e → availL (projCode e)) {S : Set ℝ} (hS : S.Nonempty) :
    codeDim availL S ≤ codeDim2 availP (S ×ˢ S) := by
  unfold codeDim2
  refine le_iInf₂ fun b hb => le_iInf fun ⟨e, he, hexp, hcov⟩ => ?_
  exact codeDim_le_of_code hb (hproj e he) (projCode_exp hexp) (subset_limsupSet_projCode hS hcov)

/-- `codeDim` in the code form of `dim_H Y > s` used by `TableLemma` and `Stages.DimGt`:
`s < codeDim2 avail Y` iff some `d > s` admits no available covering code of exponent `d`
(for rational `d`, which is the form the paper uses). -/
theorem lt_codeDim2_iff {avail : PlaneCode → Prop} {Y : Set (ℝ × ℝ)} {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal s < codeDim2 avail Y ↔
      ∃ d : ℚ, s < d ∧ ∀ e : PlaneCode, avail e → HasExponent e d → ¬ Y ⊆ limsupSet cell2 e := by
  constructor
  · intro h
    obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    change ENNReal.ofReal s < ENNReal.ofReal q at hq1
    change ENNReal.ofReal q < codeDim2 avail Y at hq2
    refine ⟨q, ?_, fun e he hed hY => ?_⟩
    · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hq1
    · have hqpos : (0 : ℚ) < q := by
        have : s < (q : ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hq1
        exact_mod_cast hs.trans_lt this
      exact absurd (codeDim2_le_of_code hqpos he hed hY) (not_le.mpr hq2)
  · rintro ⟨d, hd, hno⟩
    by_contra hle
    push Not at hle
    have hd' : ENNReal.ofReal s < ENNReal.ofReal d :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mpr hd
    obtain ⟨b, hb, hbd, e, he, heb, hY⟩ := codeDim2_lt_iff.mp (lt_of_le_of_lt hle hd')
    -- a code of exponent `b < d` also has exponent `d`
    have hbd' : (b : ℝ) ≤ d := by
      have := (ENNReal.ofReal_lt_ofReal_iff'.mp hbd).1
      exact this.le
    refine hno e he (fun n hn => (heb n hn).trans ?_) hY
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hbd' (by positivity))


/-! ## Gluing a sequence of plane codes (countable stability) -/

/-- Exponents can be raised. -/
theorem hasExponent_of_le {κ : Type*} {c : ℕ → Finset κ} {b b' : ℝ} (h : HasExponent c b)
    (hbb : b ≤ b') : HasExponent c b' := fun n hn =>
  (h n hn).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hbb (by positivity)))

/-- The codes `e 0, …, e m` together at each level `m ≥ m0`, nothing below `m0`. -/
def glue (e : ℕ → PlaneCode) (m0 : ℕ) : PlaneCode := fun m =>
  if m0 ≤ m then (Finset.range (m + 1)).biUnion (fun n => e n m) else ∅

theorem mem_glue {e : ℕ → PlaneCode} {m0 m : ℕ} {j : ℤ × ℤ} :
    j ∈ glue e m0 m ↔ m0 ≤ m ∧ ∃ n ≤ m, j ∈ e n m := by
  unfold glue
  split_ifs with h
  · simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, h, true_and]
  · simp only [Finset.notMem_empty, h, false_and]

/-- Gluing codes of exponent `b` gives a code of any exponent `b' > b` (from some level on). -/
theorem exists_glue_exp {e : ℕ → PlaneCode} {b b' : ℝ} (hb : b < b')
    (he : ∀ n, HasExponent (e n) b) : ∃ m0, HasExponent (glue e m0) b' := by
  obtain ⟨m0, hm0⟩ := exists_linear_le_rpow (sub_pos.mpr hb)
  refine ⟨max m0 1, fun m hm => ?_⟩
  unfold glue
  split_ifs with h
  · have hm1 : 1 ≤ m := le_trans (le_max_right _ _) h
    have hlin : (m + 1 : ℝ) ≤ (2 : ℝ) ^ ((b' - b) * m) := by
      have := hm0 m (le_trans (le_max_left _ _) h)
      have hm0' : (0 : ℝ) ≤ m := by positivity
      linarith
    have hcard : ((Finset.range (m + 1)).biUnion (fun n => e n m)).card ≤
        ∑ n ∈ Finset.range (m + 1), (e n m).card := Finset.card_biUnion_le
    calc (((Finset.range (m + 1)).biUnion (fun n => e n m)).card : ℝ)
        ≤ ∑ n ∈ Finset.range (m + 1), ((e n m).card : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ _n ∈ Finset.range (m + 1), (2 : ℝ) ^ (b * m) :=
          Finset.sum_le_sum fun n _ => he n m hm1
      _ = (m + 1 : ℝ) * (2 : ℝ) ^ (b * m) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 : ℝ) ^ ((b' - b) * m) * (2 : ℝ) ^ (b * m) := by gcongr
      _ = (2 : ℝ) ^ (b' * m) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- The glued code covers every point covered by the code of its bounded part. -/
theorem subset_limsupSet_glue {e : ℕ → PlaneCode} {Y : Set (ℝ × ℝ)} (m0 : ℕ)
    (hY : ∀ n : ℕ, Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) ⊆ limsupSet cell2 (e n)) :
    Y ⊆ limsupSet cell2 (glue e m0) := by
  intro p hp M
  obtain ⟨n, hn⟩ := exists_nat_ge (max |p.1| |p.2|)
  have hpn : p ∈ Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n) :=
    ⟨hp, abs_le.mp ((le_max_left _ _).trans hn), abs_le.mp ((le_max_right _ _).trans hn)⟩
  obtain ⟨m, hm, j, hj, hpj⟩ := hY n hpn (max M (max n m0))
  refine ⟨m, le_trans (le_max_left _ _) hm, j, mem_glue.mpr ⟨?_, n, ?_, hj⟩, hpj⟩
  · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm


/-! ## Unions of two line codes -/

/-- The codes `c` and `c'` together at each level `m ≥ m0`, nothing below `m0`. -/
def unionCode (c c' : LineCode) (m0 : ℕ) : LineCode := fun m =>
  if m0 ≤ m then c m ∪ c' m else ∅

theorem mem_unionCode {c c' : LineCode} {m0 m : ℕ} {j : ℤ} :
    j ∈ unionCode c c' m0 m ↔ m0 ≤ m ∧ (j ∈ c m ∨ j ∈ c' m) := by
  unfold unionCode
  split_ifs with h
  · simp only [Finset.mem_union, h, true_and]
  · simp only [Finset.notMem_empty, h, false_and]

theorem exists_unionCode_exp {c c' : LineCode} {b b' : ℝ} (hb : b < b') (hc : HasExponent c b)
    (hc' : HasExponent c' b) : ∃ m0, HasExponent (unionCode c c' m0) b' := by
  obtain ⟨m0, hm0⟩ := exists_linear_le_rpow (sub_pos.mpr hb)
  refine ⟨max m0 1, fun m hm => ?_⟩
  unfold unionCode
  split_ifs with h
  · have hm1 : 1 ≤ m := le_trans (le_max_right _ _) h
    have hlin : (2 : ℝ) ≤ (2 : ℝ) ^ ((b' - b) * m) := by
      have := hm0 m (le_trans (le_max_left _ _) h)
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    calc ((c m ∪ c' m).card : ℝ) ≤ (c m).card + (c' m).card := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ (2 : ℝ) ^ (b * m) + (2 : ℝ) ^ (b * m) := add_le_add (hc m hm1) (hc' m hm1)
      _ = 2 * (2 : ℝ) ^ (b * m) := by ring
      _ ≤ (2 : ℝ) ^ ((b' - b) * m) * (2 : ℝ) ^ (b * m) := by gcongr
      _ = (2 : ℝ) ^ (b' * m) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem limsupSet_subset_unionCode_left {c c' : LineCode} (m0 : ℕ) :
    limsupSet cell1 c ⊆ limsupSet cell1 (unionCode c c' m0) := fun x hx M => by
  obtain ⟨m, hm, j, hj, hxj⟩ := hx (max M m0)
  exact ⟨m, le_trans (le_max_left _ _) hm, j,
    mem_unionCode.mpr ⟨le_trans (le_max_right _ _) hm, Or.inl hj⟩, hxj⟩

theorem limsupSet_subset_unionCode_right {c c' : LineCode} (m0 : ℕ) :
    limsupSet cell1 c' ⊆ limsupSet cell1 (unionCode c c' m0) := fun x hx M => by
  obtain ⟨m, hm, j, hj, hxj⟩ := hx (max M m0)
  exact ⟨m, le_trans (le_max_left _ _) hm, j,
    mem_unionCode.mpr ⟨le_trans (le_max_right _ _) hm, Or.inr hj⟩, hxj⟩

/-- The code dimension of a union of two sets is the larger one, when the available codes are
closed under `unionCode`. -/
theorem codeDim_union {avail : LineCode → Prop}
    (hav : ∀ c c' m0, avail c → avail c' → avail (unionCode c c' m0)) (S T : Set ℝ) :
    codeDim avail (S ∪ T) = max (codeDim avail S) (codeDim avail T) := by
  refine le_antisymm ?_ (max_le (codeDim_mono subset_union_left)
    (codeDim_mono subset_union_right))
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  obtain ⟨b1, hb1, hb1e, c, hc, hcb, hSc⟩ := codeDim_lt_iff.mp ((le_max_left _ _).trans_lt he)
  obtain ⟨b2, hb2, hb2e, c', hc', hc'b, hTc⟩ := codeDim_lt_iff.mp ((le_max_right _ _).trans_lt he)
  have hbe : ENNReal.ofReal (max b1 b2 : ℚ) < e := by
    rcases le_total b1 b2 with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hbe
  change ENNReal.ofReal (max b1 b2 : ℚ) < ENNReal.ofReal q at hq1
  change ENNReal.ofReal q < e at hq2
  have hbq : ((max b1 b2 : ℚ) : ℝ) < q := (ENNReal.ofReal_lt_ofReal_iff'.mp hq1).1
  have hb0 : (0 : ℝ) < (max b1 b2 : ℚ) := by exact_mod_cast lt_max_of_lt_left hb1
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hb0.trans hbq
  obtain ⟨m0, hm0⟩ := exists_unionCode_exp hbq
    (hasExponent_of_le hcb (by exact_mod_cast le_max_left b1 b2))
    (hasExponent_of_le hc'b (by exact_mod_cast le_max_right b1 b2))
  exact (codeDim_le_of_code hq0 (hav c c' m0 hc hc') hm0 (union_subset
    (hSc.trans (limsupSet_subset_unionCode_left m0))
    (hTc.trans (limsupSet_subset_unionCode_right m0)))).trans hq2.le

end

end E1154.CTM
