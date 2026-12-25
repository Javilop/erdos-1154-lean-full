import Mathlib
import E1154.Dimension
import E1154.Codes
import E1154.CTM.DimensionCode

/-!
# Theorem `union` and the main dichotomy inside the final model (S17, S18)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §7): Theorem `union` and the proof of the main
theorem, re-run with the dimension computed in the final model `N = V[G_{ω₂}]`. Here that
dimension is WP1's code dimension (`codeDim`, `codeDim2` of `E1154.CTM.DimensionCode`),
relative to the codes of `N`.

`View` records how the final model is seen from the ambient universe:
- its reals;
- its sets of reals and of pairs;
- its line and plane codes.

For a transitive model `N` it is instantiated with WP1's predicates `RealsIn N`, `SetIn N`,
`Set2In N`, `LineCodeIn N`, `PlaneCodeIn N`. Then:
- `View.dim1` is `codeDimIn N`, by definition;
- `View.RenWang` is `RenWangIn N`, by definition;
- the conclusion of `ring_dichotomy_in`/`field_dichotomy_in` is `DichotomyIn N`.

The proofs follow core `E1154.Model.union_bound` and `Erdos1154.dichotomy` step by step. There
are three differences:
- every dimension is the internal one;
- the exponent `a` fed to Ren–Wang is rational, so that it is a real of `N`;
- the bounded part, the code `B` of exponent `t` and the reflection are taken inside `N`.

## Hypotheses, and who discharges them

* `View.Facts`, closure and dimension facts about `N` (WP1). Most are already WP1 stubs:
  `realsIn_ratCast`, `SetIn.subset_realsIn`, `codeDimIn_le_one`, `codeDim2In_le_two`.
  The others asked of WP1 are: the plane case of `codeDimIn_le_of_bounded_parts`, squares and
  boxes of sets of `N`, and `dim S ≤ dim (S × S)` through projected codes.
* `StagesIn.Trap θ`, Proposition `tail` at every stage. It is
  `AssemblyTail.TrapAt (coding N_θ) (RealsIn N) S^θ`, proved by `AssemblyTail.trapAt_of` from
  WP5's `tableLemmaIn` and WP2's `TailGeneric`.
* `StagesIn.Reflect`, Lemma `reflect` together with choice in `N`. The paper's form: for
  `f ∈ N` there is a closure point `θ` with `B ∈ V[G_θ]` and `f ↾ V[G_θ] ∈ V[G_θ]`. Apply
  it to a choice function `f ∈ N` that sends each code of exponent `d` to a point of `Ys`
  outside it.
* `StagesIn.SlalomNull`, the translates of `Z(S^θ)` have dimension `0` in `N`. This follows
  from `slalomNull_of_codes` once the codes `zcode S^θ K` are codes of `N`; they are
  arithmetical in `S^θ ∈ N`.

## Search record

Core `E1154.Model.union_bound`, `exists_bounded_part`, `Erdos1154.dichotomy`,
`ring_square_bound` (the ambient versions; their `dimH` steps are replaced here by the code
dimension). WP1 `codeDim_lt_iff`, `lt_codeDim2_iff`, `codeDim_mono`, `codeDim2_mono` are reused.
Mathlib: `exists_rat_btwn`, `ENNReal.toReal_mono`. No counterpart in topology-by-example
(`dimH` appears there only in statements of open problems).
-/

open Set MeasureTheory
open scoped ENNReal

namespace E1154.CTM

open Erdos1154 E1154

noncomputable section

/-- The closed square `[-C, C]²`: the same set as core's `E1154.box C`, which lives in
`E1154.Tables` (not yet ported to Lean 4.37). -/
abbrev sq (C : ℝ) : Set (ℝ × ℝ) := Icc (-C) C ×ˢ Icc (-C) C

theorem sq_mono {C C' : ℝ} (h : C ≤ C') : sq C ⊆ sq C' :=
  prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h)

/-- A code of exponent `b` has every larger exponent. -/
theorem HasExponent.mono {κ : Type*} {c : ℕ → Finset κ} {b b' : ℝ} (h : HasExponent c b)
    (hbb : b ≤ b') : HasExponent c b' := fun n hn =>
  (h n hn).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hbb (by positivity)))

/-- The final model seen from the ambient universe: its reals, its sets of reals and of
pairs, and its codes. -/
structure View where
  /-- the reals of the model -/
  reals : Set ℝ
  /-- sets of reals belonging to the model -/
  sets1 : Set ℝ → Prop
  /-- sets of pairs of reals belonging to the model -/
  sets2 : Set (ℝ × ℝ) → Prop
  /-- line codes belonging to the model -/
  code1 : LineCode → Prop
  /-- plane codes belonging to the model -/
  code2 : PlaneCode → Prop

namespace View

variable (M : View)

/-- Dimension of a set of reals computed in the model (`codeDimIn N` for `M = view N`). -/
abbrev dim1 (S : Set ℝ) : ℝ≥0∞ := codeDim M.code1 S

/-- Dimension of a set of the plane computed in the model (`codeDim2In N`). -/
abbrev dim2 (Y : Set (ℝ × ℝ)) : ℝ≥0∞ := codeDim2 M.code2 Y

/-- Ren–Wang in the model: the formula of WP1's `RenWangIn N`, for a general view. -/
def RenWang : Prop :=
  ∀ F P : Set (ℝ × ℝ), M.sets2 F → M.sets2 P → ∀ a ∈ M.reals, 0 < a → a ≤ 1 →
    0 < (M.dim2 P).toReal →
    (∀ p ∈ P, a ≤ (M.dim1 (secX F p)).toReal) →
    min (a + (M.dim2 P).toReal) (min ((3 * a + (M.dim2 P).toReal) / 2) (1 + a))
      ≤ (M.dim2 F).toReal

/-- Closure and dimension facts about the model (WP1). -/
structure Facts : Prop where
  rat_mem : ∀ q : ℚ, (q : ℝ) ∈ M.reals
  sets1_sub : ∀ S, M.sets1 S → S ⊆ M.reals
  prod_mem : ∀ S, M.sets1 S → M.sets2 (S ×ˢ S)
  inter_sq : ∀ Y, M.sets2 Y → ∀ C : ℚ, M.sets2 (Y ∩ sq C)
  dim1_le_one : ∀ S, M.dim1 S ≤ 1
  dim2_le_two : ∀ Y, M.dim2 Y ≤ 2
  dim1_le_dim2_sq : ∀ S : Set ℝ, S.Nonempty → M.dim1 S ≤ M.dim2 (S ×ˢ S)
  dim2_le_of_bounded_parts : ∀ (Y : Set (ℝ × ℝ)) (d : ℝ≥0∞), M.sets2 Y →
    (∀ n : ℕ, M.dim2 (Y ∩ sq n) ≤ d) → M.dim2 Y ≤ d

/-- Theorem `union` in the model, as a property of the model. -/
def UnionEstimate : Prop :=
  ∀ (X : Set ℝ) (P : Set (ℝ × ℝ)), M.sets1 X → M.sets2 P → 0 < M.dim1 X →
    M.dim2 P ≤ 2 * M.dim1 (images X P)

end View

universe v

/-- The stages `V[G_θ]`, seen from the ambient universe, inside the final model `M`. The
indices may live in any universe (for the iteration they are ordinals of a model, in
`ZFSet.{u}`). -/
structure StagesIn (M : View) where
  /-- stage indices -/
  ι : Type v
  /-- sets of pairs belonging to `V[G_θ]` -/
  pairs : ι → Set (ℝ × ℝ) → Prop
  /-- line codes belonging to `V[G_θ]` -/
  code1 : ι → LineCode → Prop
  /-- plane codes belonging to `V[G_θ]` -/
  code2 : ι → PlaneCode → Prop
  /-- the generic slalom `S^θ` added at coordinate `θ` -/
  slalom : ι → ℕ → Finset ℕ

namespace StagesIn

variable {M : View} (V : StagesIn M)

/-- `dim Y > s` computed in `V[G_θ]`, through its plane codes. -/
def DimGt (θ : V.ι) (Y : Set (ℝ × ℝ)) (s : ℚ) : Prop :=
  ∃ d : ℚ, s < d ∧ ∀ e : PlaneCode, V.code2 θ e → HasExponent e d → ¬ Y ⊆ limsupSet cell2 e

/-- The integer translates of `Z(S^θ)`. -/
def Translates (θ : V.ι) : Set ℝ := ⋃ z : ℤ, (fun r => (z : ℝ) + r) '' Zset (V.slalom θ)

/-- **Proposition `tail` at the stage `θ`.** This is the statement
`AssemblyTail.TrapAt K M.reals S^θ`, written with the coding `K` of `V[G_θ]` unfolded. -/
def Trap (θ : V.ι) : Prop :=
  ∀ Y : Set (ℝ × ℝ), V.pairs θ Y → ∀ C : ℚ, 0 < C → Y ⊆ sq C →
  ∀ t : ℚ, 0 < t → t < 1 → V.DimGt θ Y (2 * t) →
  ∀ B : LineCode, V.code1 θ B → HasExponent B t →
  ∀ x ∈ M.reals, x ∈ commonInputs Y (limsupSet cell1 B) → x ∈ V.Translates θ

/-- **Lemma `reflect`, with choice in the final model.** Take a code `B` and a set `Ys` of
the final model, such that no code of the final model of exponent `d` covers `Ys`. Then some
stage contains `B` and a subset `Y ⊆ Ys` that no code of the stage of exponent `d` covers. -/
def Reflect : Prop :=
  ∀ B : LineCode, M.code1 B → ∀ (d : ℚ) (Ys : Set (ℝ × ℝ)), M.sets2 Ys →
    (∀ e : PlaneCode, M.code2 e → HasExponent e d → ¬ Ys ⊆ limsupSet cell2 e) →
    ∃ θ, V.code1 θ B ∧ ∃ Y, V.pairs θ Y ∧ Y ⊆ Ys ∧
      ∀ e : PlaneCode, V.code2 θ e → HasExponent e d → ¬ Y ⊆ limsupSet cell2 e

/-- The translates of every generic slalom set have dimension `0` in the final model. -/
def SlalomNull : Prop := ∀ θ, M.dim1 (V.Translates θ) = 0

end StagesIn

/-! ## Theorem `union` in the final model -/

/-- **Theorem `union`** in the final model: `dim P ≤ 2 dim (images X P)` whenever
`dim X > 0`. All dimensions are computed in the model. -/
theorem union_bound_in {M : View} (hM : M.Facts) (V : StagesIn M) (htrap : ∀ θ, V.Trap θ)
    (hrefl : V.Reflect) (hnull : V.SlalomNull) : M.UnionEstimate := by
  intro X P hX hP hXd
  by_contra hlt
  push Not at hlt
  set E := images X P with hEdef
  have hEle := hM.dim1_le_one E
  have hPle := hM.dim2_le_two P
  have hEfin : M.dim1 E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hEle
  have hPfin : M.dim2 P ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hPle
  set e := (M.dim1 E).toReal with he
  set p := (M.dim2 P).toReal with hp
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hep : 2 * e < p := by
    have := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by norm_num) hEfin) hPfin).mpr hlt
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hp2 : p ≤ 2 := by
    have := ENNReal.toReal_mono (by norm_num) hPle
    simpa using this
  -- rationals `t, d` with `dim E < t < 1` and `2t < d < dim P`
  have hemin : e < min 1 (p / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hemin
  have ht0 : (0 : ℝ) < t := he0.trans_lt ht1
  have htone : (t : ℝ) < 1 := ht2.trans_le (min_le_left _ _)
  have htp : 2 * (t : ℝ) < p := by
    have := ht2.trans_le (min_le_right _ _)
    linarith
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn htp
  have hd0 : (0 : ℝ) ≤ d := by linarith
  -- a code `B` of the model, of exponent `t`, covering `E`
  have hEt : M.dim1 E < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hEfin]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr ht1
  obtain ⟨b, -, hbt, B, hB, hBb, hEB⟩ := codeDim_lt_iff.mp hEt
  have hBt : HasExponent B t :=
    HasExponent.mono hBb ((ENNReal.ofReal_lt_ofReal_iff ht0).mp hbt).le
  -- a bounded part of `P` of dimension `> d`
  have hPd : ENNReal.ofReal d < M.dim2 P := by
    rw [← ENNReal.ofReal_toReal hPfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hd2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal d < M.dim2 (P ∩ sq n) := by
    by_contra h
    push Not at h
    exact absurd (hM.dim2_le_of_bounded_parts P _ hP h) (not_le.mpr hPd)
  set C : ℚ := n + 1 with hCdef
  have hC : 0 < C := by positivity
  have hCr : ((C : ℚ) : ℝ) = n + 1 := by rw [hCdef]; push_cast; ring
  have hn' : ENNReal.ofReal d < M.dim2 (P ∩ sq C) := by
    refine hn.trans_le (codeDim2_mono (inter_subset_inter_right _ (sq_mono ?_)))
    rw [hCr]; linarith
  obtain ⟨d', hdd', hno⟩ := (lt_codeDim2_iff hd0).mp hn'
  -- reflection to a stage
  obtain ⟨θ, hBθ, Y, hYθ, hYsub, hYno⟩ := hrefl B hB d' _ (hM.inter_sq P hP C) hno
  have hdim : V.DimGt θ Y (2 * t) := by
    refine ⟨d', ?_, hYno⟩
    have : (2 * (t : ℝ)) < d' := hd1.trans hdd'
    exact_mod_cast this
  have htr := htrap θ Y hYθ C hC (hYsub.trans inter_subset_right) t (by exact_mod_cast ht0)
    (by exact_mod_cast htone) hdim B hBθ hBt
  -- `X` is trapped, hence of dimension `0`
  have hXsub : X ⊆ V.Translates θ := by
    intro x hx
    refine htr x (hM.sets1_sub X hX hx) ?_
    intro q hq
    exact hEB ⟨x, hx, q, (hYsub hq).1, rfl⟩
  have h0 := (codeDim_mono hXsub).trans_eq (hnull θ)
  exact absurd hXd (not_lt.mpr h0)

/-! ## The dichotomy in the final model -/

/-- **Growth and dichotomy in the model.** A nonempty set of reals of the model, closed
under `x ↦ u x + v` for `u, v` in it, has dimension `0` or `1` in the model. -/
theorem dichotomy_in {M : View} (hM : M.Facts) (rw : M.RenWang) (hunion : M.UnionEstimate)
    (R : Set ℝ) (hR : M.sets1 R) (hne : R.Nonempty)
    (hclosed : ∀ u ∈ R, ∀ v ∈ R, ∀ x ∈ R, u * x + v ∈ R) :
    M.dim1 R = 0 ∨ M.dim1 R = 1 := by
  have hle := hM.dim1_le_one R
  rcases eq_or_lt_of_le hle with h1 | hlt1
  · exact Or.inr h1
  by_cases hz : M.dim1 R = 0
  · exact Or.inl hz
  exfalso
  have hfin : M.dim1 R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  set r := (M.dim1 R).toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos hz hfin
  have hr1 : r < 1 := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hlt1
    simpa using this
  set P := R ×ˢ R with hPdef
  have hP := hM.prod_mem R hR
  have hPle := hM.dim2_le_two P
  have hPfin : M.dim2 P ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hPle
  set q := (M.dim2 P).toReal with hq
  have hrq : r ≤ q := ENNReal.toReal_mono hPfin (hM.dim1_le_dim2_sq R hne)
  -- a rational exponent `a` just below `dim R`
  have hlo : max 0 (max (2 * r / 3) (2 * r - 1)) < r :=
    max_lt hr0 (max_lt (by linarith) (by linarith))
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlo
  have hm0 := le_max_left 0 (max (2 * r / 3) (2 * r - 1))
  have hm1 := le_max_right 0 (max (2 * r / 3) (2 * r - 1))
  have hm2 := le_max_left (2 * r / 3) (2 * r - 1)
  have hm3 := le_max_right (2 * r / 3) (2 * r - 1)
  have ha0 : (0 : ℝ) < a := by linarith
  have ha3 : 2 * r < 3 * a := by linarith
  have ha4 : 2 * r < 1 + a := by linarith
  have hsec : ∀ p ∈ P, (a : ℝ) ≤ (M.dim1 (secX P p)).toReal := by
    intro p hp
    have hsub : R ⊆ secX P p := fun x hx => ⟨hx, hclosed p.1 hp.1 p.2 hp.2 x hx⟩
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hM.dim1_le_one _))
      (codeDim_mono hsub)
    linarith
  have hgrow := rw P P hP hP a (hM.rat_mem a) ha0 (by linarith) (hr0.trans_le hrq) hsec
  have hq2 : 2 * r < q := by
    rcases min_le_iff.mp hgrow with h | h
    · linarith
    · rcases min_le_iff.mp h with h | h
      · linarith
      · linarith
  -- Theorem `union` with `X = R`, `P = R × R`
  have hu := hunion R P hR hP (pos_of_ne_zero hz)
  have hsub : images R P ⊆ R := by
    rintro _ ⟨x, hx, p, hp, rfl⟩
    exact hclosed p.1 hp.1 p.2 hp.2 x hx
  have hu' : M.dim2 P ≤ 2 * M.dim1 R := hu.trans (by gcongr; exact codeDim_mono hsub)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) hu'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  linarith

/-- The dichotomy for subrings of `ℝ` belonging to the model. -/
theorem ring_dichotomy_in {M : View} (hM : M.Facts) (rw : M.RenWang)
    (hunion : M.UnionEstimate) (R : Subring ℝ) (hR : M.sets1 R) :
    M.dim1 R = 0 ∨ M.dim1 R = 1 :=
  dichotomy_in hM rw hunion R hR ⟨0, R.zero_mem⟩
    fun _ hu _ hv _ hx => R.add_mem (R.mul_mem hu hx) hv

/-- The dichotomy for subfields of `ℝ` belonging to the model. -/
theorem field_dichotomy_in {M : View} (hM : M.Facts) (rw : M.RenWang)
    (hunion : M.UnionEstimate) (F : Subfield ℝ) (hF : M.sets1 F) :
    M.dim1 F = 0 ∨ M.dim1 F = 1 :=
  ring_dichotomy_in hM rw hunion F.toSubring hF

/-- **The main theorem in the final model**, from Ren–Wang in the model, the model facts,
Proposition `tail` at every stage, Lemma `reflect` and the null slalom sets. The conclusion
is WP1's `DichotomyIn N` for `M = view N`. -/
theorem main_dichotomy_in {M : View} (hM : M.Facts) (rw : M.RenWang) (V : StagesIn M)
    (htrap : ∀ θ, V.Trap θ) (hrefl : V.Reflect) (hnull : V.SlalomNull) :
    (∀ R : Subring ℝ, M.sets1 R → M.dim1 R = 0 ∨ M.dim1 R = 1) ∧
    (∀ F : Subfield ℝ, M.sets1 F → M.dim1 F = 0 ∨ M.dim1 F = 1) :=
  have hu := union_bound_in hM V htrap hrefl hnull
  ⟨ring_dichotomy_in hM rw hu, field_dichotomy_in hM rw hu⟩

/-! ## The translates of a slalom set have code dimension zero -/

/-- The code of the integer translates of `Z(S)`: at the level `N_k`, for `k ≥ K`, the
words of `S_k` shifted by the integers `z ∈ [-k, k]`; no cells at the other levels. It is
arithmetical in `S`. -/
def zcode (S : ℕ → Finset ℕ) (K : ℕ) : LineCode := fun n =>
  open Classical in
  if h : ∃ k, Nk k = n then
    if K ≤ Nat.find h then
      ((S (Nat.find h)) ×ˢ Finset.Icc (-(Nat.find h : ℤ)) (Nat.find h)).image
        fun wz => (wz.1 : ℤ) + wz.2 * 2 ^ n
    else ∅
  else ∅

theorem find_Nk {k : ℕ} (h : ∃ k', Nk k' = Nk k) : Nat.find h = k :=
  Nk_strictMono.injective (Nat.find_spec h)

theorem zcode_Nk (S : ℕ → Finset ℕ) {K k : ℕ} (hk : K ≤ k) :
    zcode S K (Nk k) = ((S k) ×ˢ Finset.Icc (-(k : ℤ)) k).image
      fun wz => (wz.1 : ℤ) + wz.2 * 2 ^ Nk k := by
  unfold zcode
  split_ifs with h1 h2
  · rw [find_Nk h1]
  · exact absurd (by rw [find_Nk h1]; exact hk) h2
  · exact absurd ⟨k, rfl⟩ h1

/-- Every translate of `Z(S)` lies in the limsup set of each code `zcode S K`. -/
theorem translates_subset_zcode (S : ℕ → Finset ℕ) (K : ℕ) :
    (⋃ z : ℤ, (fun r => (z : ℝ) + r) '' Zset S) ⊆ limsupSet cell1 (zcode S K) := by
  intro x hx M0
  obtain ⟨z, hz⟩ := mem_iUnion.mp hx
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨k, hk, w, hw, hrw⟩ := hr (max M0 (max K z.natAbs))
  have hkM : M0 ≤ k := (le_max_left _ _).trans hk
  have hkK : K ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hkz : z.natAbs ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  refine ⟨Nk k, hkM.trans (Nk_strictMono.id_le k), (w : ℤ) + z * 2 ^ Nk k, ?_, ?_⟩
  · rw [zcode_Nk S hkK]
    refine Finset.mem_image.mpr ⟨(w, z), Finset.mem_product.mpr ⟨hw, ?_⟩, rfl⟩
    rw [Finset.mem_Icc]
    constructor <;> omega
  · have hrw' : r ∈ cell1 (Nk k) (w : ℤ) := hrw
    have hp : (0 : ℝ) < 2 ^ Nk k := by positivity
    have e1 : (((w : ℤ) + z * 2 ^ Nk k : ℤ) : ℝ) / 2 ^ Nk k = (w : ℝ) / 2 ^ Nk k + z := by
      push_cast; field_simp
    have e2 : ((((w : ℤ) + z * 2 ^ Nk k : ℤ) : ℝ) + 1) / 2 ^ Nk k
        = ((w : ℝ) + 1) / 2 ^ Nk k + z := by
      push_cast; field_simp; ring
    simp only [cell1, mem_Icc, Int.cast_natCast] at hrw'
    show (z : ℝ) + r ∈ cell1 (Nk k) ((w : ℤ) + z * 2 ^ Nk k)
    simp only [cell1, mem_Icc]
    rw [e1, e2]
    constructor <;> linarith [hrw'.1, hrw'.2]

theorem two_mul_add_one_le_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega

theorem three_le_Bk (k : ℕ) : 3 ≤ Bk k := by
  have h := ex_ge k
  unfold Bk
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (ex k / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- For a slalom `S` and `b > 0`, the code `zcode S K` has exponent `b` once `K ≥ 2/b`. -/
theorem zcode_hasExponent (S : ℕ → Finset ℕ) (hS : IsSlalom S) {b : ℝ} (hb : 0 < b) {K : ℕ}
    (hK : 2 / b ≤ K) : HasExponent (zcode S K) b := by
  intro n hn
  unfold zcode
  split_ifs with h hK'
  · set k := Nat.find h with hkdef
    have hnk : Nk k = n := Nat.find_spec h
    have hcard : ((((S k) ×ˢ Finset.Icc (-(k : ℤ)) k).image
        fun wz => (wz.1 : ℤ) + wz.2 * 2 ^ n).card : ℝ) ≤ (2 : ℝ) ^ (2 * Bk k : ℕ) := by
      have h1 := Finset.card_image_le (s := (S k) ×ˢ Finset.Icc (-(k : ℤ)) k)
        (f := fun wz => (wz.1 : ℤ) + wz.2 * 2 ^ n)
      rw [Finset.card_product, Int.card_Icc] at h1
      have h2 : (k + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
      rw [h2] at h1
      have h3 : 2 * k + 1 ≤ 2 ^ Bk k :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (le_Bk k)) 1).trans
          (two_mul_add_one_le_two_pow (three_le_Bk k))
      have h4 : (S k).card * (2 * k + 1) ≤ 2 ^ (2 * Bk k) := by
        rw [show 2 * Bk k = Bk k + Bk k by ring, pow_add]
        exact Nat.mul_le_mul (hS k) h3
      exact_mod_cast h1.trans h4
    refine hcard.trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [← hnk, ← Bk_sq k]
    push_cast
    have hBK : (K : ℝ) ≤ Bk k := by exact_mod_cast hK'.trans (le_Bk k)
    have h2b : 2 ≤ b * Bk k := by
      have := (div_le_iff₀ hb).mp (hK.trans hBK)
      linarith
    have hB0 : (0 : ℝ) ≤ Bk k := by positivity
    nlinarith
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- The translates of `Z(S)` have code dimension `0` relative to any family of codes that
contains the codes `zcode S K`. -/
theorem slalomNull_of_codes (avail : LineCode → Prop) (S : ℕ → Finset ℕ) (hS : IsSlalom S)
    (hc : ∀ K, avail (zcode S K)) :
    codeDim avail (⋃ z : ℤ, (fun r => (z : ℝ) + r) '' Zset S) = 0 := by
  refine le_antisymm (le_of_forall_gt fun ε hε => ?_) bot_le
  obtain ⟨q, hq0, hqε⟩ : ∃ q : ℚ, 0 < q ∧ ENNReal.ofReal q < ε := by
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hε
    refine ⟨q, ?_, hq.2⟩
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal q := hq.1
    exact_mod_cast ENNReal.ofReal_pos.mp h0
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / (q : ℝ))
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  exact (codeDim_le_of_code hq0 (hc K) (zcode_hasExponent S hS hq' hK)
    (translates_subset_zcode S K)).trans_lt hqε

/-- `SlalomNull` from the slalom property and the codes `zcode S^θ K` being codes of the
final model. -/
theorem StagesIn.slalomNull_of {M : View} (V : StagesIn M) (hS : ∀ θ, IsSlalom (V.slalom θ))
    (hc : ∀ θ K, M.code1 (zcode (V.slalom θ) K)) : V.SlalomNull := fun θ =>
  slalomNull_of_codes M.code1 _ (hS θ) (hc θ)

end

end E1154.CTM
