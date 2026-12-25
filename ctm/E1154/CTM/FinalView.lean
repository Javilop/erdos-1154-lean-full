import Mathlib
import E1154.CTM.Interfaces
import E1154.CTM.WP1Stubs
import E1154.CTM.AssemblyUnion
import E1154.CTM.AssemblyStubsCTM

/-!
# The final model as a `View`, and `DichotomyIn` from the assembly

For a transitive model `N`, `view N` reads the reals, sets, pairs and codes of `N` through WP1's
predicates. Then:
- `(view N).dim1` is `codeDimIn N` and `(view N).dim2` is `codeDim2In N` (by `rfl`);
- `(view N).RenWang` is `RenWangIn N` (by `Iff.rfl`);
- `view_facts` assembles `View.Facts (view N)` from WP1's lemmas.

`dichotomyIn_of` gives WP1's `DichotomyIn N` from Ren–Wang in `N` and the three stage hypotheses
of `AssemblyUnion.main_dichotomy_in`. `stagesIn_slalomNull` discharges `SlalomNull` from the
slaloms being in `N`.

## Search record

Only our own modules are used (`E1154.CTM.Interfaces`, `WP1Stubs`, `AssemblyUnion`).
-/

open Set MeasureTheory
open scoped ENNReal

universe u

namespace E1154.CTM

open TopologyByExample.Forcing Erdos1154 E1154

noncomputable section

/-- The transitive model `N` seen from the ambient universe. -/
def view (N : Set ZFSet.{u}) : View where
  reals := RealsIn N
  sets1 := SetIn N
  sets2 := Set2In N
  code1 := LineCodeIn N
  code2 := PlaneCodeIn N

theorem view_dim1 (N : Set ZFSet.{u}) (S : Set ℝ) : (view N).dim1 S = codeDimIn N S := rfl

theorem view_dim2 (N : Set ZFSet.{u}) (Y : Set (ℝ × ℝ)) : (view N).dim2 Y = codeDim2In N Y :=
  rfl

/-- `RenWangIn N` is Ren–Wang for `view N`. -/
theorem renWangIn_iff_view (N : Set ZFSet.{u}) : RenWangIn N ↔ (view N).RenWang := Iff.rfl

/-- The model facts used by Theorem `union` and the dichotomy hold in every transitive model. -/
theorem view_facts (N : Set ZFSet.{u}) [TransitiveModel N] : (view N).Facts where
  rat_mem q := realsIn_ratCast q
  sets1_sub _ hS := SetIn.subset_realsIn hS
  prod_mem _ hS := set2In_prod hS
  inter_sq _ hY C := set2In_inter_sq hY C
  dim1_le_one S := codeDimIn_le_one S
  dim2_le_two Y := codeDim2In_le_two Y
  dim1_le_dim2_sq _ hS := codeDimIn_le_codeDim2In_sq hS
  dim2_le_of_bounded_parts _ _ hY h := codeDim2In_le_of_bounded_parts hY h

/-- `SlalomNull` from the generic slaloms: slaloms that belong to `N`. -/
theorem stagesIn_slalomNull {N : Set ZFSet.{u}} [TransitiveModel N] (V : StagesIn (view N))
    (hS : ∀ θ, IsSlalom (V.slalom θ)) (hN : ∀ θ, SlalomIn N (V.slalom θ)) : V.SlalomNull :=
  V.slalomNull_of hS fun θ K => lineCodeIn_zcode (hN θ) K

/-- **The dichotomy inside `N`** (WP1's `DichotomyIn N`), from Ren–Wang in `N`,
Proposition `tail` at every stage, Lemma `reflect` and the generic slaloms. -/
theorem dichotomyIn_of {N : Set ZFSet.{u}} [TransitiveModel N] (rw : RenWangIn N)
    (V : StagesIn (view N)) (htrap : ∀ θ, V.Trap θ) (hrefl : V.Reflect)
    (hS : ∀ θ, IsSlalom (V.slalom θ)) (hN : ∀ θ, SlalomIn N (V.slalom θ)) : DichotomyIn N :=
  main_dichotomy_in (view_facts N) rw V htrap hrefl (stagesIn_slalomNull V hS hN)

end

end E1154.CTM
