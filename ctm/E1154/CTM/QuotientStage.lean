/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license.
-/
import E1154.CTM.QuotientCS
import TopologyByExample.Forcing.ProperIteration.Stages

/-!
# The quotient at a stage of an iteration of length `ω₂`

For a countable support iteration `S` of length `ω₂` over `M` (topology-by-example's
`ProperIteration`) and a generic `G` on the last poset, take the stage model
`M[G_α] = M.extend _ (generic_upTo hG hα)`. That is WP3's `stageModel hG θ` for the paper's
iteration. In it, the conditions `{r : r ↾ α ∈ G}` of the last poset, ordered as there, form a
forcing poset on which `G` is generic. This gives the fields `Q`, `H` and `generic` of
`E1154.CTM.TailForm` with `N` the stage model.

Search record: `upTo`, `generic_upTo` (topology-by-example `ProperIteration/Stages`); the rest
is `csIter_quotient_generic` (`QuotientCS`).
-/

universe u

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing ProperIteration

variable {M : CTM.{u}} {S : CSIterSpec M (aleph2In M.carrier)} {G : Set ZFSet.{u}}

/-- **The quotient at a stage.** -/
theorem stage_quotient_generic (hG : IsGeneric (csIterPoset M S (ZFSet.mem_insert _ _)) G)
    {α : ZFSet.{u}} (hα : α ∈ aleph2In M.carrier) :
    ∃ Q : ForcingPoset (M.extend _ (generic_upTo hG hα)).carrier,
      Q.P = ZFSet.sep (fun r => restrict r α ∈ G) (csIterPoset M S (ZFSet.mem_insert _ _)).P ∧
      Q.one = ∅ ∧
      (∀ a b, Q.Le a b ↔ a ∈ Q.P ∧ b ∈ Q.P ∧ (csIterPoset M S (ZFSet.mem_insert _ _)).Le a b) ∧
      IsGeneric Q G :=
  let π := csIterProjection S (ZFSet.mem_insert_of_mem _ hα) (ZFSet.mem_insert _ _)
    (isOrdinal_aleph2In.isTransitive _ hα)
  ⟨π.quotient hG, rfl, rfl, fun _ _ => π.quotient_le_iff hG, π.quotient_isGeneric hG⟩

end ForcingToolkit.CTM
