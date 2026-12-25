import Mathlib
import E1154.Model
import E1154.Numbers
import E1154.Explicit

/-!
# Main theorem (conditional form)

Theorem 6 (the table lemma) is now a theorem (`tableLemma`, files `Game` to
`Numbers`). The statement below depends only on the three named hypotheses
`RenWang`, `Stages.TailPrinciple` and `Stages.Reflection` on an abstract record
`V : Stages` of the intermediate models; they are theorem arguments, not axioms.
-/

open Set
open scoped ENNReal

namespace E1154

open Erdos1154

/-- **Erdős #1154 in the final model**, with Theorem 6 discharged. -/
theorem erdos1154_conditional (V : Stages) (rw : RenWang) (tail : V.TailPrinciple)
    (refl : V.Reflection) :
    (∀ R : Subring ℝ, dimH (R : Set ℝ) = 0 ∨ dimH (R : Set ℝ) = 1) ∧
    (∀ F : Subfield ℝ, dimH (F : Set ℝ) = 0 ∨ dimH (F : Set ℝ) = 1) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a) ∧
    (¬ ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ F : Subfield ℝ, dimH (F : Set ℝ) = a) :=
  erdos1154_final_model V rw tail refl tableLemma

end E1154

#print axioms E1154.tableLemma
#print axioms E1154.erdos1154_conditional
