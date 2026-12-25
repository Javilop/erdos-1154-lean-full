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

end

end E1154.CTM
