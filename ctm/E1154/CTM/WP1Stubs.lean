import Mathlib
import E1154.CTM.Interfaces

/-!
# WP1 interface stubs (statements fixed, proofs in progress)

Every placeholder proof here is marked `-- TODO(WP1)` and will be replaced by a proof in
`E1154.CTM.Reals*` / `E1154.CTM.Dimension*` without changing the statement. Other work packages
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

/-! ## The reals of a model form a subfield of `ℝ` (absoluteness of the operations) -/

theorem realsIn_ratCast (q : ℚ) : (q : ℝ) ∈ RealsIn N := by
  sorry -- TODO(WP1)

theorem realsIn_add {x y : ℝ} (hx : x ∈ RealsIn N) (hy : y ∈ RealsIn N) :
    x + y ∈ RealsIn N := by
  sorry -- TODO(WP1)

theorem realsIn_neg {x : ℝ} (hx : x ∈ RealsIn N) : -x ∈ RealsIn N := by
  sorry -- TODO(WP1)

theorem realsIn_mul {x y : ℝ} (hx : x ∈ RealsIn N) (hy : y ∈ RealsIn N) :
    x * y ∈ RealsIn N := by
  sorry -- TODO(WP1)

theorem realsIn_inv {x : ℝ} (hx : x ∈ RealsIn N) : x⁻¹ ∈ RealsIn N := by
  sorry -- TODO(WP1)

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

/-- A set of the plane of `N` has its points in `N`. -/
theorem Set2In.fst_mem {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) {p : ℝ × ℝ} (hp : p ∈ Y) :
    p.1 ∈ RealsIn N ∧ p.2 ∈ RealsIn N := by
  sorry -- TODO(WP1)

/-! ## Internal dimension -/

theorem codeDimIn_le_one (S : Set ℝ) : codeDimIn N S ≤ 1 := by
  sorry -- TODO(WP1)

theorem codeDim2In_le_two (Y : Set (ℝ × ℝ)) : codeDim2In N Y ≤ 2 := by
  sorry -- TODO(WP1)

theorem codeDimIn_union (S T : Set ℝ) :
    codeDimIn N (S ∪ T) = max (codeDimIn N S) (codeDimIn N T) := by
  sorry -- TODO(WP1)

/-- Countable stability, for a sequence of sets whose union belongs to `N` piecewise: if the
sets `S ∩ [-n, n]` all have internal dimension `≤ d`, so does `S`. -/
theorem codeDimIn_le_of_bounded_parts {S : Set ℝ} {d : ℝ≥0∞}
    (h : ∀ n : ℕ, codeDimIn N (S ∩ Icc (-(n : ℝ)) n) ≤ d) : codeDimIn N S ≤ d := by
  sorry -- TODO(WP1)

/-! ## Closure facts used by the assembly (for WP3) -/

theorem set2In_prod {S : Set ℝ} (hS : SetIn N S) : Set2In N (S ×ˢ S) := by
  sorry -- TODO(WP1)

theorem set2In_inter_sq {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) (C : ℚ) :
    Set2In N (Y ∩ (Icc (-(C : ℝ)) C ×ˢ Icc (-(C : ℝ)) C)) := by
  sorry -- TODO(WP1)

theorem codeDimIn_le_codeDim2In_sq {S : Set ℝ} (hS : S.Nonempty) :
    codeDimIn N S ≤ codeDim2In N (S ×ˢ S) := by
  sorry -- TODO(WP1)

theorem codeDim2In_le_of_bounded_parts {Y : Set (ℝ × ℝ)} {d : ℝ≥0∞}
    (h : ∀ n : ℕ, codeDim2In N (Y ∩ (Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n)) ≤ d) :
    codeDim2In N Y ≤ d := by
  sorry -- TODO(WP1)

/-! ## Definability of the code relations (for WP5) -/

/-- Being a real code is first-order over `N`. -/
theorem definable_isRealCode : DefinablePred N (fun ρ => IsRealCode.{u} (ρ 0)) := by
  sorry -- TODO(WP1)

/-- Rational linear inequalities between coded reals are first-order over `N`. -/
theorem definable_linear_le (a b c : ℚ) :
    DefinablePred N (fun ρ => IsRealCode.{u} (ρ 0) ∧ IsRealCode.{u} (ρ 1) ∧
      (a : ℝ) * decode (ρ 0) + b * decode (ρ 1) ≤ c) := by
  sorry -- TODO(WP1)

/-- Rational linear inequalities on a coded point of the plane are first-order over `N`. -/
theorem definable_planeCode_linear_le (a b c : ℚ) :
    DefinablePred N (fun ρ => ∃ p : ℝ × ℝ, ρ 0 = planeCode.{u} p ∧
      (a : ℝ) * p.1 + b * p.2 ≤ c) := by
  sorry -- TODO(WP1)

/-- Strict rational linear inequalities on a coded point of the plane are first-order over
`N`. -/
theorem definable_planeCode_linear_lt (a b c : ℚ) :
    DefinablePred N (fun ρ => ∃ p : ℝ × ℝ, ρ 0 = planeCode.{u} p ∧
      (a : ℝ) * p.1 + b * p.2 < c) := by
  sorry -- TODO(WP1)

/-- Membership of a coded real in the limsup set of a line code of `N` is first-order over `N`
(through the graph of the code). -/
theorem definable_mem_limsupSet :
    DefinablePred N (fun ρ => IsRealCode.{u} (ρ 0) ∧
      ∃ c : LineCode, ρ 1 = st (lineGraph c) ∧ decode (ρ 0) ∈ limsupSet cell1 c) := by
  sorry -- TODO(WP1)

end

end E1154.CTM
