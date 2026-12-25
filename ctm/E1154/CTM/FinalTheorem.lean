import Mathlib
import E1154.CTM.FinalSentence
import E1154.CTM.FinalView

/-!
# The consistency certificate from the assembly (WP3)

`consistentWithZFC_of_stages`: a countable transitive model carrying the data of the assembly
(`dichotomyIn_of` in `FinalView`) gives topology-by-example's `ConsistentWithZFC` certificate for
the dichotomy with Mathlib's `dimH` (`DimDichotomy`, `FinalSentence`).

Search record: glue between our own `FinalSentence` and `FinalView`; nothing to reuse.
-/

namespace E1154.CTM

open TopologyByExample.Forcing

/-- The certificate from one countable transitive model with the assembly's data. -/
noncomputable def consistentWithZFC_of_stages
    (h : ∃ M : CTM.{0}, RenWangIn M.carrier ∧ ∃ V : StagesIn (view M.carrier),
      (∀ θ, V.Trap θ) ∧ V.Reflect ∧ (∀ θ, IsSlalom (V.slalom θ)) ∧
        ∀ θ, SlalomIn M.carrier (V.slalom θ)) :
    ConsistentWithZFC DimDichotomy :=
  consistentWithZFC_of (by
    obtain ⟨M, hrw, V, htrap, hrefl, hS, hN⟩ := h
    exact ⟨M, dichotomyIn_of hrw V htrap hrefl hS hN⟩)

end E1154.CTM
