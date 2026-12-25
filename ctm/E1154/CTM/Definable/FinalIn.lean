import Mathlib
import E1154.CTM.Definable.RunIn
import E1154.CTM.CodedFinal

/-!
# The eventual values of the run inside a transitive model (WP5)

From the code of the run (`real_runCode`), the packed code of the final state
`sfin = ⟨Tstar, Lfin⟩` is a real of `N` (`real_sfin`, by `evS_runCode` and `arith_evS`), hence
the row code of the stabilized tables (`real_Tstar`) and the exception code of all groups
(`planeCodeIn_excCode`, by `excCodeC_iff` and `arith_excCodeC`).

Search record (25 Dec 2026): WP1 `ArithBridge` (`arith_real`), WP1 `RealsArith` (`flat`, `flat2`,
`real_flat_iff`, `real_flat2_iff`, `flat2_eq`, `pair_mem_flat`), WP5 `RunIn`, WP5 `CodedFinal`.
The rest is new.
-/

universe u

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

namespace E1154.CTM

open E1154

noncomputable section

variable {N : Set ZFSet.{u}} [TransitiveModel N] {I : Type} [LinearOrder I] [WellFoundedLT I]
  {ι : I ↪ ℕ}

/-- **The packed code of the final state is a real of the model.** -/
theorem real_sfin {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F) (ℓ0 : ℕ)
    (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ) : Real N (stCode ι (sfin P ℓ0 hG)) := by
  have hr := arith_real (N := N) (arith_evS 0).toArith (O := fun _ => runCode ι P ℓ0)
    (fun _ => real_runCode h ℓ0)
  rw [← evS_runCode ι P ℓ0 hG]
  exact hr

/-- **The stabilized tables are coded in the model.** -/
theorem real_Tstar {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F) (ℓ0 : ℕ)
    (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ) : Real N (rowCode ι (P.Tstar ℓ0 hG)) := by
  have hr := arith_real (N := N) (ArithOn.mem 0 (f := fun n : ℕ => Nat.pair 0 n)
    (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)).toArith
    (O := fun _ => stCode ι (sfin P ℓ0 hG)) (fun _ => real_sfin h ℓ0 hG)
  rw [rowCode_Tstar ι P ℓ0 hG]
  exact hr

variable (ι) in
/-- The oracles of the exception code: the final state, and the line graph in place `4`. -/
def excOrc (P : Setup I) (ℓ0 : ℕ) (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ) : Oracle :=
  fun i => if i = 4 then flat (lineGraph P.c) else stCode ι (sfin P ℓ0 hG)

/-- **The exception code is a plane code of the model.** -/
theorem planeCodeIn_excCode {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F)
    (ℓ0 : ℕ) (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ) : PlaneCodeIn N (P.excCode ℓ0 hG) := by
  have hB : excOrc ι P ℓ0 hG 0 = stCode ι (sfin P ℓ0 hG) := by simp [excOrc]
  have hB4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ excOrc ι P ℓ0 hG 4 ↔
      ((ia : ℤ) - ib) ∈ P.c n := by
    intro n ia ib
    have e : excOrc ι P ℓ0 hG 4 = flat (lineGraph P.c) := by simp [excOrc]
    rw [e]
    exact pair_mem_flat
  have hBr : ∀ i, Real N (excOrc ι P ℓ0 hG i) := by
    intro i
    by_cases hi : i = 4
    · have e : excOrc ι P ℓ0 hG i = flat (lineGraph P.c) := by simp [excOrc, hi]
      rw [e]
      exact real_flat_iff.mpr h.hc
    · have e : excOrc ι P ℓ0 hG i = stCode ι (sfin P ℓ0 hG) := by simp [excOrc, hi]
      rw [e]
      exact real_sfin h ℓ0 hG
  have hr := arith_real (N := N) (arith_excCodeC h.prim ℓ0).toArith_pt hBr
  unfold PlaneCodeIn
  rw [← real_flat2_iff, flat2_eq (Q := fun n a b c e => ExcCodeC E ℓ0 (excOrc ι P ℓ0 hG)
    (n, (a, b), (c, e))) (fun n a b c e =>
      (excCodeC_iff ι P ℓ0 hG h.agrees hB hB4 (n, (a, b), (c, e))).symm)]
  exact hr

end

end E1154.CTM
