import Mathlib
import E1154.Dimension
import E1154.CTM.Reals

/-!
# Interfaces of WP1 for the internal-model route

This file fixes the statements that WP2–WP5 build on. The definitions of reals, sets of reals,
subrings, codes and internal dimension are in `E1154.CTM.Reals`; the generic cut codes are in
`E1154.CTM.RealsCut` (namespace `ForcingToolkit.CTM`). Here:

* `RenWangIn N`: the Ren–Wang estimate (core's `Erdos1154.PlanarEstimate`) relativised to a
  transitive model `N`, with sets of `N`, reals of `N` and dimension computed in `N`. It is a
  ZFC theorem, so it holds in every model of ZFC, but it is not formalised anywhere; it stays a
  named hypothesis, as in `core`.
* `renWangIn_univ_iff`: in the ambient universe it is *exactly* `PlanarEstimate`, so the
  hypothesis means Ren–Wang and nothing stronger.
* `DichotomyIn N`: every subring and every subfield of the reals of `N` (belonging to `N`) has
  dimension `0` or `1` computed in `N`; `dichotomyIn_univ_iff` shows that in the ambient
  universe this is the Mathlib statement proved conditionally by `erdos1154_conditional`.
* `DichotomyInZF N`: the same, stated for `R : ZFSet` with `IsSubringOfRealsIn`, as in
  `INTERNAL-MODEL-PLAN.md`; `dichotomyInZF_iff` shows the two forms agree.
-/

open Set MeasureTheory
open scoped ENNReal

universe u

namespace E1154.CTM

open TopologyByExample.Forcing Erdos1154

noncomputable section

/-- **Ren–Wang inside `N`** (code form of `Erdos1154.PlanarEstimate`): for sets `F, P` of the
plane belonging to `N` and a real `a ∈ (0,1]` of `N`, if `dim P > 0` and every section of `F`
over a line of `P` has dimension `≥ a`, all computed in `N`, then `dim F` computed in `N` is at
least `min (a + dim P) ((3a + dim P)/2) (1 + a)`. -/
def RenWangIn (N : Set ZFSet.{u}) : Prop :=
  ∀ F P : Set (ℝ × ℝ), Set2In N F → Set2In N P → ∀ a ∈ RealsIn N, 0 < a → a ≤ 1 →
    0 < (codeDim2In N P).toReal →
    (∀ p ∈ P, a ≤ (codeDimIn N (secX F p)).toReal) →
    min (a + (codeDim2In N P).toReal) (min ((3 * a + (codeDim2In N P).toReal) / 2) (1 + a))
      ≤ (codeDim2In N F).toReal

/-- **Faithfulness of `RenWangIn`**: in the ambient universe it is exactly the Mathlib-level
hypothesis `PlanarEstimate` of `core`. -/
theorem renWangIn_univ_iff : RenWangIn (Set.univ : Set ZFSet.{u}) ↔ PlanarEstimate := by
  unfold RenWangIn PlanarEstimate planeDim lineDim
  simp only [set2In_univ, realsIn_univ, Set.mem_univ, codeDimIn_univ, codeDim2In_univ,
    forall_const]

/-- **The dichotomy inside `N`** for subrings and subfields of the reals of `N`. -/
def DichotomyIn (N : Set ZFSet.{u}) : Prop :=
  (∀ R : Subring ℝ, SetIn N (R : Set ℝ) →
      codeDimIn N (R : Set ℝ) = 0 ∨ codeDimIn N (R : Set ℝ) = 1) ∧
  (∀ F : Subfield ℝ, SetIn N (F : Set ℝ) →
      codeDimIn N (F : Set ℝ) = 0 ∨ codeDimIn N (F : Set ℝ) = 1)

/-- **Faithfulness of `DichotomyIn`**: in the ambient universe it is the Mathlib statement. -/
theorem dichotomyIn_univ_iff : DichotomyIn (Set.univ : Set ZFSet.{u}) ↔
    (∀ R : Subring ℝ, dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1) ∧
    (∀ F : Subfield ℝ, dimH (F : Set ℝ) = 0 ∨ dimH (F : Set ℝ) = 1) := by
  unfold DichotomyIn
  simp only [setIn_univ, codeDimIn_univ, true_implies]

/-- The dichotomy in the form of `INTERNAL-MODEL-PLAN.md`, for sets `R ∈ N` of codes. -/
def DichotomyInZF (N : Set ZFSet.{u}) : Prop :=
  (∀ R ∈ N, IsSubringOfRealsIn N R →
      codeDimIn N (realsOf R) = 0 ∨ codeDimIn N (realsOf R) = 1) ∧
  (∀ R ∈ N, IsSubfieldOfRealsIn N R →
      codeDimIn N (realsOf R) = 0 ∨ codeDimIn N (realsOf R) = 1)

theorem dichotomyInZF_iff (N : Set ZFSet.{u}) : DichotomyInZF N ↔ DichotomyIn N := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun R hR => ?_, fun F hF => ?_⟩
    · have h := h1 _ hR (isSubringOfRealsIn_iff.mpr ⟨R, rfl, hR⟩)
      rwa [realsOf_codeSet] at h
    · have h := h2 _ hF (isSubfieldOfRealsIn_iff.mpr ⟨F, rfl, hF⟩)
      rwa [realsOf_codeSet] at h
  · rintro ⟨h1, h2⟩
    refine ⟨fun R _ hR => ?_, fun R _ hR => ?_⟩
    · obtain ⟨S, rfl, hS⟩ := isSubringOfRealsIn_iff.mp hR
      rw [realsOf_codeSet]
      exact h1 S hS
    · obtain ⟨F, rfl, hF⟩ := isSubfieldOfRealsIn_iff.mp hR
      rw [realsOf_codeSet]
      exact h2 F hF

end

end E1154.CTM
