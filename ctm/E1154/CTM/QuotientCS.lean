/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license.
-/
import E1154.CTM.QuotientGeneric
import TopologyByExample.Forcing.Iteration.Splice

/-!
# The factor lemma for countable support iterations

For stages `θ ≤ δ ≤ κ` of a countable support iteration `spec` over `M`, restriction
`q ↦ q ↾ θ` is a projection of `P_δ` onto `P_θ`. With `QuotientGeneric`, an `M`-generic `G`
on `P_δ` gives the `M`-generic `G_θ = G ∩ P_θ`. In `M[G_θ]`, the conditions
`{r ∈ P_δ : r ↾ θ ∈ G}` with the order of `P_δ` form a forcing poset, and `G` is
`M[G_θ]`-generic on it.

Search record (reuse first, 25 Dec 2026): every ingredient is in
topology-by-example@bc1c08a (Iteration/CountableSupport and Iteration/Splice):
`csIterP_mono`, `csIterP_restrict_mem`, `csIter_le_restrict`, `csIter_le_restrict_self`,
`csIterConcat_props`, `CSIter.restrict_self`, `csIterPoset_le_iff` and `mem_csIterP`. The
projection and the factor lemma themselves are not there (`csIter_generic_restrict` is the first
half only).
-/

universe u

noncomputable section

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing

variable {M : CTM.{u}} {κ : ZFSet.{u}}

/-- The graph of `q ↦ q ↾ θ` on `P_δ`. -/
def csRestrictGraph (spec : CSIterSpec M κ) {θ δ : ZFSet.{u}} (hθ : θ ∈ insert κ κ)
    (hδ : δ ∈ insert κ κ) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ q ∈ (csIterPoset M spec hδ).P, z = ZFSet.pair q (restrict q θ))
    (ZFSet.prod (csIterPoset M spec hδ).P (csIterPoset M spec hθ).P)

theorem csIter_restrict_mem (spec : CSIterSpec M κ) {θ δ : ZFSet.{u}} (hθ : θ ∈ insert κ κ)
    (hδ : δ ∈ insert κ κ) {r : ZFSet.{u}} (hr : r ∈ (csIterPoset M spec hδ).P) :
    restrict r θ ∈ (csIterPoset M spec hθ).P :=
  csIterP_restrict_mem spec (csIter_isOrdinal spec hθ) (csIter_mem_M spec hθ)
    (csIter_mem_M spec hδ) hr

/-- Restriction to an earlier stage is a projection. -/
def csIterProjection (spec : CSIterSpec M κ) {θ δ : ZFSet.{u}}
    (hθ : θ ∈ insert κ κ) (hδ : δ ∈ insert κ κ) (hθδ : θ ⊆ δ) :
    Projection (csIterPoset M spec hθ) (csIterPoset M spec hδ) where
  f q := restrict q θ
  graph := csRestrictGraph spec hθ hδ
  graph_mem := by
    have hθM := csIter_mem_M spec hθ
    have hPδ := (csIterPoset M spec hδ).P_mem
    exact TransitiveModel.sep_mem_of_definable (by zfdef)
      (TransitiveModel.prod_mem hPδ (csIterPoset M spec hθ).P_mem)
  mem_graph r hr x := by
    constructor
    · intro h
      obtain ⟨-, q, -, he⟩ := ZFSet.mem_sep.mp h
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp he
      subst h1
      exact h2
    · rintro rfl
      exact ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hr, csIter_restrict_mem spec hθ hδ hr⟩, r, hr, rfl⟩
  sub p hp := csIterP_mono spec (csIter_mem_M spec hθ) (csIter_mem_M spec hδ) hθδ hp
  le_of_le p q h := by
    obtain ⟨hp, hq, hdom, hall⟩ := (csIterPoset_le_iff spec hθ).mp h
    have hsub := csIterP_mono spec (csIter_mem_M spec hθ) (csIter_mem_M spec hδ) hθδ
    refine (csIterPoset_le_iff spec hδ).mpr ⟨hsub hp, hsub hq, hdom, fun β _ hβq => ?_⟩
    exact hall β (((mem_csIterP spec hθ).mp hq).2.2.1 hβq) hβq
  f_mem r hr := csIter_restrict_mem spec hθ hδ hr
  le_f r hr := csIter_le_restrict_self spec hθ hδ hθδ hr
  f_mono r r' h := csIter_le_restrict spec hθ hδ h
  f_id p hp := by
    obtain ⟨-, hfun, hdom, -⟩ := (mem_csIterP spec hθ).mp hp
    exact CSIter.restrict_self hfun hdom
  amalg d hd s hs hsd := by
    obtain ⟨h1, -, h3, h4⟩ := csIterConcat_props spec hθ hδ hθδ hs hd hsd
    exact ⟨_, h1, h3, h4⟩

/-- **Factor lemma for countable support iterations.** For an `M`-generic `G` on `P_δ` and
`θ ≤ δ`, `G_θ = G ∩ P_θ` is `M`-generic. In `M[G_θ]`, the quotient
`{r ∈ P_δ : r ↾ θ ∈ G}` with the order of `P_δ` is a forcing poset on which `G` is
generic. -/
theorem csIter_quotient_generic (spec : CSIterSpec M κ) {θ δ : ZFSet.{u}}
    (hθ : θ ∈ insert κ κ) (hδ : δ ∈ insert κ κ) (hθδ : θ ⊆ δ)
    {G : Set ZFSet.{u}} (hG : IsGeneric (csIterPoset M spec hδ) G) :
    ∃ (hGθ : IsGeneric (csIterPoset M spec hθ) {p | p ∈ (csIterPoset M spec hθ).P ∧ p ∈ G})
      (Q : ForcingPoset (M.extend _ hGθ).carrier),
      Q.P = ZFSet.sep (fun r => restrict r θ ∈ G) (csIterPoset M spec hδ).P ∧
      Q.one = ∅ ∧
      (∀ a b, Q.Le a b ↔ a ∈ Q.P ∧ b ∈ Q.P ∧ (csIterPoset M spec hδ).Le a b) ∧
      IsGeneric Q G :=
  let π := csIterProjection spec hθ hδ hθδ
  ⟨π.isGeneric_genOn hG, π.quotient hG, rfl, rfl, fun _ _ => π.quotient_le_iff hG,
    π.quotient_isGeneric hG⟩

end ForcingToolkit.CTM

end
