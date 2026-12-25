import Mathlib
import TopologyByExample.Forcing.FilterMiller.Calculus
import E1154.CTM.Reals

/-!
# The reals of a transitive model form a subfield of `ℝ` (WP1, S10)

The cut of `x + y`, `-x`, `x * y` and `x⁻¹` is given by a first-order formula in the cuts of
`x` and `y` with arithmetic on dyadic triples (`ForcingToolkit.CTM.cut_add`, `cut_neg`,
`cut_mul`, `cut_inv_of_pos`); the cut of a rational is arithmetic (`cut_ratCast`). By
topology-by-example's definability calculus for transitive models (`FilterMiller.STerm`,
`STerm.real_of`, the `rdef` tactic), these cuts belong to every transitive model containing
the cuts of `x` and `y`. So `RealsIn N` is a subfield of `ℝ` (`realsInSubfield`).

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `PartitionTight.Uniform`
(`arithClosed_reals`: the reals of a model are closed under arithmetical definitions, as sets
of naturals), `FilterMiller.Calculus` (`rdef`); neither gives the field operations of `ℝ` on
codes. Mathlib: none (no transitive models). `gh search code --language lean`: "subfield reals
transitive model", "Dedekind cut ZFSet" give nothing.
-/

open Set

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

noncomputable section

/-! ## Environments and dyadic arithmetic as terms -/

/-- The environment with two given sets in front. -/
def env2 (a b : ZFSet.{u}) : ℕ → ZFSet.{u} := fun i => if i = 0 then a else b

@[simp] theorem env2_zero (a b : ZFSet.{u}) : env2 a b 0 = a := by simp [env2]

@[simp] theorem env2_one (a b : ZFSet.{u}) : env2 a b 1 = b := by simp [env2]

theorem env2_mem {N : Set ZFSet.{u}} {a b : ZFSet.{u}} (ha : a ∈ N) (hb : b ∈ N) :
    ∀ i, env2 a b i ∈ N := fun i => by
  unfold env2
  split_ifs
  exacts [ha, hb]

variable {N : Set ZFSet.{u}} [TransitiveModel N]

theorem term_dyAdd {t s : (ℕ → ZFSet.{u}) → ℕ × ℕ × ℕ} (ht : Term N t) (hs : Term N s) :
    Term N (fun ρ => dyAdd (t ρ) (s ρ)) := by
  simp only [dyAdd]
  rdef [ht, hs]

theorem term_dyMul {t s : (ℕ → ZFSet.{u}) → ℕ × ℕ × ℕ} (ht : Term N t) (hs : Term N s) :
    Term N (fun ρ => dyMul (t ρ) (s ρ)) := by
  simp only [dyMul]
  rdef [ht, hs]

theorem term_dyNeg {t : (ℕ → ZFSet.{u}) → ℕ × ℕ × ℕ} (ht : Term N t) :
    Term N (fun ρ => dyNeg (t ρ)) := by
  simp only [dyNeg]
  rdef [ht]

theorem definable_dy_lt {t s : (ℕ → ZFSet.{u}) → ℕ × ℕ × ℕ} (ht : Term N t) (hs : Term N s) :
    DefinablePred N (fun ρ => dy (t ρ) < dy (s ρ)) := by
  simp only [dy_lt_iff]
  rdef [ht, hs]

theorem definable_dy_lt_one {t : (ℕ → ZFSet.{u}) → ℕ × ℕ × ℕ} (ht : Term N t) :
    DefinablePred N (fun ρ => dy (t ρ) < 1) := by
  simp only [dy_lt_one_iff]
  rdef [ht]

theorem definable_dy_nonpos {t : (ℕ → ZFSet.{u}) → ℕ × ℕ × ℕ} (ht : Term N t) :
    DefinablePred N (fun ρ => dy (t ρ) ≤ 0) := by
  simp only [dy_nonpos_iff]
  rdef [ht]

/-! ## Closure of the reals of a model under the field operations -/

theorem realsIn_ratCast (q : ℚ) : (q : ℝ) ∈ RealsIn N := by
  show Real N (cut (q : ℝ))
  rw [cut_ratCast]
  exact STerm.real (by rdef)

theorem realsIn_add {x y : ℝ} (hx : x ∈ RealsIn N) (hy : y ∈ RealsIn N) :
    x + y ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {r : ℕ × ℕ × ℕ | ∃ t : ℕ × ℕ × ℕ,
      t ∈ rd (ℕ × ℕ × ℕ) (ρ 0) ∧ ∃ s : ℕ × ℕ × ℕ, s ∈ rd (ℕ × ℕ × ℕ) (ρ 1) ∧
        dy r < dy (dyAdd t s)}) := by
    rdef [definable_dy_lt, term_dyAdd]
  have h := STerm.real_of hT (env2_mem hx hy)
  simp only [env2_zero, env2_one, realCode, rd_st] at h
  rw [← cut_add] at h
  exact h

theorem realsIn_neg {x : ℝ} (hx : x ∈ RealsIn N) : -x ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {r : ℕ × ℕ × ℕ | ∃ s : ℕ × ℕ × ℕ,
      s ∉ rd (ℕ × ℕ × ℕ) (ρ 0) ∧ dy r < dy (dyNeg s)}) := by
    rdef [definable_dy_lt, term_dyNeg]
  have h := STerm.real_of hT (env2_mem hx hx)
  simp only [env2_zero, realCode, rd_st] at h
  rw [← cut_neg] at h
  exact h

theorem realsIn_mul {x y : ℝ} (hx : x ∈ RealsIn N) (hy : y ∈ RealsIn N) :
    x * y ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {r : ℕ × ℕ × ℕ | ∃ t : ℕ × ℕ × ℕ,
      t ∈ rd (ℕ × ℕ × ℕ) (ρ 0) ∧ ∃ t' : ℕ × ℕ × ℕ, t' ∉ rd (ℕ × ℕ × ℕ) (ρ 0) ∧
      ∃ s : ℕ × ℕ × ℕ, s ∈ rd (ℕ × ℕ × ℕ) (ρ 1) ∧ ∃ s' : ℕ × ℕ × ℕ,
      s' ∉ rd (ℕ × ℕ × ℕ) (ρ 1) ∧
        dy r < dy (dyMul t s) ∧ dy r < dy (dyMul t s') ∧ dy r < dy (dyMul t' s) ∧
        dy r < dy (dyMul t' s')}) := by
    rdef [definable_dy_lt, term_dyMul]
  have h := STerm.real_of hT (env2_mem hx hy)
  simp only [env2_zero, env2_one, realCode, rd_st] at h
  rw [← cut_mul] at h
  exact h

theorem realsIn_inv_of_pos {x : ℝ} (hx : x ∈ RealsIn N) (hpos : 0 < x) : x⁻¹ ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {r : ℕ × ℕ × ℕ | dy r ≤ 0 ∨ ∃ s : ℕ × ℕ × ℕ,
      s ∉ rd (ℕ × ℕ × ℕ) (ρ 0) ∧ dy (dyMul r s) < 1}) := by
    rdef [definable_dy_nonpos, definable_dy_lt_one, term_dyMul]
  have h := STerm.real_of hT (env2_mem hx hx)
  simp only [env2_zero, realCode, rd_st] at h
  rw [← cut_inv_of_pos hpos] at h
  exact h

theorem realsIn_inv {x : ℝ} (hx : x ∈ RealsIn N) : x⁻¹ ∈ RealsIn N := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have h := realsIn_neg (realsIn_inv_of_pos (realsIn_neg hx) (neg_pos.mpr hneg))
    rwa [inv_neg, neg_neg] at h
  · rw [inv_zero]
    exact_mod_cast realsIn_ratCast (N := N) 0
  · exact realsIn_inv_of_pos hx hpos

/-- **The reals of a transitive model form a subfield of `ℝ`.** -/
def realsInSubfield (N : Set ZFSet.{u}) [TransitiveModel N] : Subfield ℝ where
  carrier := RealsIn N
  zero_mem' := by exact_mod_cast realsIn_ratCast (N := N) 0
  one_mem' := by exact_mod_cast realsIn_ratCast (N := N) 1
  add_mem' := realsIn_add
  neg_mem' := realsIn_neg
  mul_mem' := realsIn_mul
  inv_mem' := fun _ hx => realsIn_inv hx

@[simp] theorem coe_realsInSubfield (N : Set ZFSet.{u}) [TransitiveModel N] :
    (realsInSubfield N : Set ℝ) = RealsIn N := rfl

end

end E1154.CTM
