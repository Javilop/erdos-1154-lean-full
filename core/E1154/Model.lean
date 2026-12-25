import Mathlib
import E1154.Tables

/-!
# The final model, its stages, and the assembly of Theorems 11 and 1

**Point of view.** Lean's ambient universe plays the role of the final model
`V[G_{ω₂}]`. Mathlib's `ℝ`, `dimH`, `Subring ℝ` are the final model's objects,
so the conclusion `ring_dichotomy_final` is a genuine statement about every
subring of `ℝ` *in that model*.

The intermediate models `V[G_θ]` cannot be built inside Lean without a forcing
library. They are represented by the abstract structure `Stages`, which records
which codes and which sets of parameters belong to a stage, and the generic
slalom added at coordinate `θ`. The forcing facts used by the paper are explicit
named hypotheses (`Prop`s taken as theorem arguments, never `axiom`s):

* `RenWang`              — Ren–Wang, Furstenberg sets estimate in the plane
                           (arXiv 2308.08819v3, Theorem 1.1), in the slope–intercept chart.
* `Stages.Reflection`    — Lemma 12 of the paper (closure-point reflection).
* `Stages.TailPrinciple` — the forcing content of §5.3 (fusion into table form),
                           Lemma 9 (thinning), §6 (freezing, finite witnesses,
                           maximum principle) and `V[G_θ] ⊨ ZFC`: *if* Theorem 6
                           holds, then Proposition 10 holds at every stage.
                           Since Theorem 6 is proved (`tableLemma`, Numbers.lean),
                           this hypothesis is equivalent to `Trap`.

§5.4 (`2^ℵ₀ = ℵ₂`, cardinal preservation) is a property of the model that the
dichotomy does not use; it is not formalised here.

Everything else is proved: Lemma 3 (`Codes.lean`), Lemma 4 from `RenWang`
(`Dimension.lean`), Theorem 6 with Lemma 5 (`Game.lean` … `Numbers.lean`), the
reduction Theorem 11 ⟸ Prop. 10 + Lemma 12 below, and the dichotomy for
subrings and subfields (`Main.lean`).
-/

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace E1154

open Erdos1154

noncomputable section

/-- **Ren–Wang, Theorem 1.1** (K. Ren, H. Wang, *Furstenberg sets estimate in the
plane*, arXiv:2308.08819v3): for `s ∈ (0,1]`, `t ∈ [0,2]`, every `(s,t)`-Furstenberg
set `F ⊆ ℝ²` has `dim_H F ≥ min(s+t, (3s+t)/2, s+1)`.
Here the line family is the set of non-vertical lines `y = ux + v`, `(u,v) ∈ P`;
the slope–intercept chart is locally bi-Lipschitz onto the affine Grassmannian, so
`dim_H` of the line family equals `dim_H P`; and `F ∩ ℓ_{(u,v)}` is bi-Lipschitz
to its projection `secX F (u,v)` on the first axis. The extra hypothesis
`0 < dim P` only weakens what is assumed. This is `PlanarEstimate` of
`Dimension.lean`. -/
abbrev RenWang : Prop := PlanarEstimate

/-- Abstract record of the stages `V[G_θ]` of the iteration, seen from the final model. -/
structure Stages where
  /-- stage indices (ordinals `θ < ω₂` of cofinality `ω₁` in the paper) -/
  ι : Type
  /-- line codes belonging to `V[G_θ]` -/
  code1 : ι → Set LineCode
  /-- plane codes belonging to `V[G_θ]` -/
  code2 : ι → Set PlaneCode
  /-- sets of parameters belonging to `V[G_θ]` -/
  sets2 : ι → Set (Set (ℝ × ℝ))
  /-- the generic slalom `S^θ` added at coordinate `θ` -/
  slalom : ι → ℕ → Finset ℕ
  /-- options have at most `2^{B_k}` words (definition of the forcing, §3, §5.1) -/
  slalom_ok : ∀ θ, IsSlalom (slalom θ)

namespace Stages

variable (V : Stages)

/-- `dim_H Y > s` computed in `V[G_θ]`, through codes of `V[G_θ]` (Lemma 3 in `V[G_θ]`). -/
def DimGt (θ : V.ι) (Y : Set (ℝ × ℝ)) (s : ℝ) : Prop :=
  ∃ d > s, ∀ e ∈ V.code2 θ, HasExponent e d → ¬ Y ⊆ limsupSet cell2 e

/-- The trapped set of Proposition 10: inputs sending every old parameter into `B`. -/
def Trapped (Y : Set (ℝ × ℝ)) (B : LineCode) : Set ℝ := commonInputs Y (limsupSet cell1 B)

/-- **Proposition 10** at every stage: for `Y ∈ V[G_θ]` bounded with `dim_H Y > 2t`
in `V[G_θ]`, and a code `B ∈ V[G_θ]` of exponent `t ∈ (0,1)` (rational, as in §7),
the trapped set of the final model lies in the integer translates of `Z(S^θ)`. -/
def Trap : Prop :=
  ∀ θ (Y : Set (ℝ × ℝ)), Y ∈ V.sets2 θ → (∃ C, 0 < C ∧ Y ⊆ box C) →
  ∀ t : ℚ, 0 < t → t < 1 → V.DimGt θ Y (2 * t) →
  ∀ B ∈ V.code1 θ, HasExponent B t →
    Trapped Y B ⊆ ⋃ z : ℤ, (fun x => (z : ℝ) + x) '' Zset (V.slalom θ)

/-- **Lemma 12 (reflection)** of the paper. For a code `B` and a function `f` on plane
codes in the final model, there is a stage containing `B` such that the image under
`f` of the stage's codes of a fixed rational exponent belongs to the stage.
(Paper: the restriction of `f` to the real codes of `V[G_θ]` belongs to `V[G_θ]`,
and code validity for a fixed rational exponent is absolute.) -/
def Reflection : Prop :=
  ∀ (B : LineCode) (f : PlaneCode → ℝ × ℝ) (d : ℚ), ∃ θ, B ∈ V.code1 θ ∧
    f '' {e | e ∈ V.code2 θ ∧ HasExponent e d} ∈ V.sets2 θ

/-- **Tail principle** (forcing content of §5.3, Lemma 9 and §6, together with
`V[G_θ] ⊨ ZFC`): Theorem 6, a ZFC theorem, holds in every `V[G_θ]`; applied to the
frozen tail tables of a purported counterexample it yields Proposition 10. -/
def TailPrinciple : Prop := TableLemma → V.Trap

end Stages

/-! ## Theorem 11 from Proposition 10 and Lemma 12 -/

theorem exists_bounded_part (P : Set (ℝ × ℝ)) (d : ℝ) (h : ENNReal.ofReal d < dimH P) :
    ∃ C : ℝ, 0 < C ∧ ENNReal.ofReal d < dimH (P ∩ box C) := by
  have hU : P = ⋃ n : ℕ, P ∩ box ((n : ℝ) + 1) := by
    ext p; simp only [mem_iUnion, mem_inter_iff, box, mem_prod, mem_Icc]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_gt (max |p.1| |p.2|)
      refine ⟨n, hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      · have h1 := le_max_left |p.1| |p.2|
        have h2 := le_max_right |p.1| |p.2|
        have := abs_le.mp (le_of_lt (lt_of_le_of_lt h1 hn))
        have := abs_le.mp (le_of_lt (lt_of_le_of_lt h2 hn))
        linarith
    · rintro ⟨n, hp, _⟩; exact hp
  rw [hU, dimH_iUnion] at h
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp h
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- **Theorem 11**, in the final model: `dim_H (images X P) ≥ ½ dim_H P` whenever
`dim_H X > 0`. -/
theorem union_bound (V : Stages) (htrap : V.Trap) (hrefl : V.Reflection)
    (X : Set ℝ) (P : Set (ℝ × ℝ)) (hX : 0 < dimH X) :
    dimH P ≤ 2 * dimH (images X P) := by
  classical
  by_contra hlt
  push Not at hlt
  set E := images X P
  have hEfin : dimH E ≠ ⊤ := (Real.dimH_lt_top E).ne
  have hEle : dimH E ≤ 1 := (dimH_mono (subset_univ E)).trans_eq Real.dimH_univ
  -- rationals `t, d` with `dim E < t`, `2t < d < dim P`, `t < 1`
  have hP2 : dimH E < dimH P / 2 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num), mul_comm]; exact hlt
  have hPle : dimH P ≤ 2 := by
    have : dimH P ≤ dimH (univ : Set (ℝ × ℝ)) := dimH_mono (subset_univ P)
    have hU : dimH (univ : Set (ℝ × ℝ)) = 2 := by
      rw [Real.dimH_of_nonempty_interior (by rw [interior_univ]; exact univ_nonempty)]
      rw [Module.finrank_prod, Module.finrank_self]; norm_num
    rwa [hU] at this
  have hEr : (dimH E).toReal < min 1 ((dimH P).toReal / 2) := by
    have hPfin : dimH P ≠ ⊤ := ne_top_of_le_ne_top (by simp) hPle
    have h1 : (dimH E).toReal < (dimH P).toReal / 2 := by
      have := (ENNReal.toReal_lt_toReal hEfin (by simp [ENNReal.div_eq_top, hPfin])).mpr hP2
      rwa [ENNReal.toReal_div] at this
    have h2 : (dimH P).toReal / 2 ≤ 1 := by
      have := ENNReal.toReal_mono (by simp) hPle
      simp at this; linarith
    exact lt_min (lt_of_lt_of_le h1 h2) h1
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hEr
  have hd' : 2 * (t : ℝ) < (dimH P).toReal := by
    have := lt_of_lt_of_le ht2 (min_le_right _ _); linarith
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn hd'
  have ht0 : (0 : ℝ) < t := lt_of_le_of_lt ENNReal.toReal_nonneg ht1
  have ht1' : (t : ℝ) < 1 := lt_of_lt_of_le ht2 (min_le_left _ _)
  have hd0 : (0 : ℝ) < d := by linarith
  have hPd : ENNReal.ofReal d < dimH P := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal hd0.le (ne_top_of_le_ne_top (by simp) hPle)]; exact hd2
  -- a bounded part of `P` of dimension `> d`
  obtain ⟨C, hC, hYs⟩ := exists_bounded_part P d hPd
  set Ys := P ∩ box C
  have hYne : Ys.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, dimH_empty] at hYs
    exact absurd hYs (not_lt.mpr (by simp))
  -- a code of exponent `t` covering `E`
  have hEt : dimH E < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hEfin]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr ht1
  obtain ⟨B, hB, hEB⟩ := code_of_dimH_lt_line E t ht0 hEt
  -- the choice function `f`
  have hmiss : ∀ e : PlaneCode, HasExponent e d → ∃ y ∈ Ys, y ∉ limsupSet cell2 e := by
    intro e he
    by_contra hall; push Not at hall
    have := (dimH_mono hall).trans (dimH_plane_code_le e d hd0.le he)
    exact absurd hYs (not_lt.mpr this)
  let f : PlaneCode → ℝ × ℝ := fun e =>
    if he : HasExponent e d then Classical.choose (hmiss e he) else hYne.some
  have hf : ∀ e, f e ∈ Ys := by
    intro e; simp only [f]; split_ifs with he
    · exact (Classical.choose_spec (hmiss e he)).1
    · exact hYne.some_mem
  have hf2 : ∀ e, HasExponent e d → f e ∉ limsupSet cell2 e := by
    intro e he; simp only [f, dif_pos he]; exact (Classical.choose_spec (hmiss e he)).2
  -- reflection
  obtain ⟨θ, hBθ, hYθ⟩ := hrefl B f d
  set Y := f '' {e | e ∈ V.code2 θ ∧ HasExponent e d}
  have hYsub : Y ⊆ Ys := by rintro _ ⟨e, _, rfl⟩; exact hf e
  have hdim : V.DimGt θ Y (2 * t) := by
    refine ⟨d, by exact_mod_cast hd1, fun e he hed hsub => ?_⟩
    exact hf2 e hed (hsub ⟨e, ⟨he, hed⟩, rfl⟩)
  have htr := htrap θ Y hYθ ⟨C, hC, hYsub.trans inter_subset_right⟩ t (by exact_mod_cast ht0)
    (by exact_mod_cast ht1') hdim B hBθ hB
  -- `X` is trapped
  have hXt : X ⊆ Stages.Trapped Y B := by
    intro x hx p hp
    exact hEB ⟨x, hx, p, (hYsub hp).1, rfl⟩
  have h0 := (dimH_mono (hXt.trans htr)).trans_eq (translates_dimH_zero _ (V.slalom_ok θ))
  exact absurd hX (not_lt.mpr (le_of_eq (le_antisymm h0 (by simp))))

/-- Theorem 11 in the `toReal` form of `Dimension.lean`. -/
theorem unionEstimate_of_stages (V : Stages) (htrap : V.Trap) (hrefl : V.Reflection) :
    UnionEstimate := by
  intro X P hX
  have h := union_bound V htrap hrefl X P hX
  have hfin : dimH (images X P) ≠ ⊤ := (Real.dimH_lt_top _).ne
  unfold planeDim lineDim
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

/-! ## Theorem 1 (dichotomy part) in the final model -/

/-- **Main theorem, conditional form.** Given the named hypotheses and Theorem 6, every
subring and every subfield of `ℝ` in the final model has Hausdorff dimension `0` or `1`,
and both universal statements of Erdős problem 1154 fail. -/
theorem erdos1154_final_model (V : Stages) (rw : RenWang) (tail : V.TailPrinciple)
    (refl : V.Reflection) (table : TableLemma) :
    (∀ R : Subring ℝ, dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1) ∧
    (∀ F : Subfield ℝ, dimH (F : Set ℝ) = 0 ∨ dimH (F : Set ℝ) = 1) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ F : Subfield ℝ, dimH (F : Set ℝ) = a) := by
  have hu := unionEstimate_of_stages V (tail table) refl
  exact ⟨ring_dichotomy rw hu, field_dichotomy rw hu,
    erdos_1154_i_neg_of_estimates rw hu, erdos_1154_ii_neg_of_estimates rw hu⟩

end

end E1154
