import Mathlib
import E1154.CTM.Interfaces
import E1154.CTM.RealsArith
import E1154.CTM.RealsSets
import E1154.CTM.DimensionDef

/-!
# WP1 interface stubs (statements fixed, proofs in progress)

Every placeholder proof here is marked `-- TODO(WP1)` and will be replaced by a proof in
`E1154.CTM.Reals*` / `E1154.CTM.Dimension*` without changing the statement. Proved so far and
moved out: the field operations on `RealsIn N`, `codeDimIn_le_one`, `codeDim2In_le_two` and
`codeDimIn_le_codeDim2In_sq` (`E1154.CTM.RealsArith`), `set2In_prod` and `set2In_inter_sq`
(`E1154.CTM.RealsSets`), `codeDim2In_le_of_bounded_parts` (`E1154.CTM.DimensionDef`), and
`Set2In.fst_mem` (`E1154.CTM.Reals`). Other work packages
may build on these statements now; their axiom reports will show `sorryAx` until WP1 lands.
-/

open Set MeasureTheory
open scoped ENNReal

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM
  Erdos1154 E1154

noncomputable section

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-! ## The `Real.ofDigits` bridge -/

/-- A binary digit set of `N` gives a real of `N`. -/
theorem realsIn_binVal {A : Set ℕ} (hA : Real N A) : binVal A ∈ RealsIn N := by
  sorry -- TODO(WP1)

/-- A real of `N` in `[0,1)` has its binary digit set in `N`. -/
theorem exists_binVal {x : ℝ} (hx : x ∈ RealsIn N) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∃ A : Set ℕ, Real N A ∧ binVal A = x := by
  sorry -- TODO(WP1)

/-! ## Sets of reals built inside `N` -/

/-- Sections of a set of the plane of `N` over a line of `N` are sets of `N`. -/
theorem setIn_secX {F : Set (ℝ × ℝ)} (hF : Set2In N F) {p : ℝ × ℝ} (hp1 : p.1 ∈ RealsIn N)
    (hp2 : p.2 ∈ RealsIn N) : SetIn N (secX F p) := by
  sorry -- TODO(WP1)

/-! ## Internal dimension -/

/-- Countable stability for a set of `N`: if the sets `S ∩ [-n, n]` all have internal dimension
`≤ d`, so does `S`. (`SetIn N S` is needed: the codes of the parts are chosen inside `N`.) -/
theorem codeDimIn_le_of_bounded_parts {S : Set ℝ} {d : ℝ≥0∞} (hS : SetIn N S)
    (h : ∀ n : ℕ, codeDimIn N (S ∩ Icc (-(n : ℝ)) n) ≤ d) : codeDimIn N S ≤ d := by
  sorry -- TODO(WP1)

end

end E1154.CTM
