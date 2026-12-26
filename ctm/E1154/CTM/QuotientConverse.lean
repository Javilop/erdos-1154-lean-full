/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license.
-/
import E1154.CTM.QuotientStage

/-!
# The converse of the factor lemma

`QuotientGeneric.lean` shows: for a projection `π` of `R` onto the subposet `P` of a ctm `M`
and an `M`-generic `G` on `R`, the quotient `R / G_P = {r ∈ R : π r ∈ G}` is a forcing poset
of `M[G_P]` on which `G` is generic. This file proves the converse direction. If `H` is
`M[G_P]`-generic on `R / G_P`, then
* `quotient_generic_isGeneric`: `H` is `M`-generic on `R`;
* `genOn_eq_of_quotient`: `H` and `G` have the same conditions in `P`, so `M[H_P] = M[G_P]`.

So an `M[G_P]`-generic filter on the quotient is an `M`-generic filter on `R` extending the
same `G_P`. `stage_quotient_generic'` restates `stage_quotient_generic` (`QuotientStage.lean`)
for the stages `α < ω₂` of a countable support iteration with this converse added.

The proofs. Upward closure in `R` holds because the projection is monotone and `G_P` is
upward closed. A dense `D ∈ M` of `R` meets the quotient densely (`quotient_dense_of_dense`
with the ground-definable property `q ∈ D`), and `D ∩ R / G_P` is a set of `M[G_P]`, so `H`
meets it. For the conditions in `P`: `π p = p` gives `H_P ⊆ G_P`, and an `M`-generic filter
contained in a filter is equal to it (`generic_eq_of_subset`, by the dense set of conditions
below `p` or with no extension below `p`).

Search record (26 Dec 2026): topology-by-example@bc1c08a has no converse of a factor lemma and
no maximality lemma for generic filters (`grep` for `eq_of_subset` and `maximal` in
`Forcing/`); `Layer008` has only `IsGeneric.meets_denseBelow`.
`CompleteEmbedding.preimage_isGeneric` (Layer016) pulls generic filters back along complete
embeddings, the other direction. `gh search code "quotient generic converse"` and
`gh search code "generic filter maximal"` (`--language lean`) found nothing. The dense set of
the maximality lemma is WP1's `Projection.decided` (`QuotientGeneric.lean`).
-/

universe u

noncomputable section

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing

section Maximal

variable {M : Set ZFSet.{u}} [TransitiveModel M]

/-- An `M`-generic filter is maximal: if it is contained in a filter, the two are equal. -/
theorem generic_eq_of_subset {P : ForcingPoset M} {G₁ G₂ : Set ZFSet.{u}}
    (h₁ : IsGeneric P G₁) (h₂ : IsFilter P G₂) (hsub : G₁ ⊆ G₂) : G₁ = G₂ := by
  refine Set.Subset.antisymm hsub fun p hp => ?_
  have hpP : p ∈ P.P := h₂.subset hp
  have hpM : p ∈ M := TransitiveModel.trans P.P_mem hpP
  have hEM : ZFSet.sep (fun q => P.Le q p) P.P ∈ M :=
    TransitiveModel.sep_mem_of_definable (by zfdef [definable_le P]) P.P_mem
  obtain ⟨q, hqG, hqD⟩ := h₁.meets_dense _ (Projection.decided_mem P hEM)
    (Projection.decided_dense P _)
  obtain ⟨-, hqD⟩ := ZFSet.mem_sep.mp hqD
  rcases hqD with hqE | hno
  · exact h₁.upward hqG hpP (ZFSet.mem_sep.mp hqE).2
  · exfalso
    obtain ⟨r, hrG, hrq, hrp⟩ := h₂.directed (hsub hqG) hp
    have hrP : r ∈ P.P := h₂.subset hrG
    exact hno r hrP hrq (ZFSet.mem_sep.mpr ⟨hrP, hrp⟩)

end Maximal

section Converse

variable {M : CTM.{u}} {P R : ForcingPoset M.carrier} (π : Projection P R)
  {G : Set ZFSet.{u}} (hG : IsGeneric R G)

namespace Projection

/-- **Converse of the factor lemma.** A filter generic over `M[G_P]` on the quotient `R / G_P`
is generic over `M` on `R`. -/
theorem quotient_generic_isGeneric {H : Set ZFSet.{u}} (hH : IsGeneric (π.quotient hG) H) :
    IsGeneric R H := by
  have hHQ : ∀ r, r ∈ H → r ∈ π.quotP G := fun r hr => hH.subset hr
  refine ⟨⟨fun r hr => (π.mem_quotP.mp (hHQ r hr)).1, hH.one_mem, ?_, ?_⟩, ?_⟩
  · intro r s hr hs hrs
    have hrQ := hHQ r hr
    have hsQ : s ∈ π.quotP G := π.mem_quotP.mpr ⟨hs, hG.upward (π.mem_quotP.mp hrQ).2
      (π.sub _ (π.f_mem s hs)) (π.le_of_le (π.f_mono hrs))⟩
    exact hH.upward hr hsQ ((π.quotient_le_iff hG).mpr ⟨hrQ, hsQ, hrs⟩)
  · intro r s hr hs
    obtain ⟨t, htH, htr, hts⟩ := hH.directed hr hs
    exact ⟨t, htH, ((π.quotient_le_iff hG).mp htr).2.2, ((π.quotient_le_iff hG).mp hts).2.2⟩
  · intro D hDM hD
    have hdense := π.quotient_dense_of_dense hG (TF := fun q => q ∈ D) (by zfdef)
      fun p hp => by
        obtain ⟨q, hqD, hqp⟩ := hD p hp
        exact ⟨q, hqp.mem_left, hqp, hqD⟩
    have hGP := π.isGeneric_genOn hG
    have hsub : M.carrier ⊆ (M.extend P hGP).carrier := subset_genericExtension P hGP.one_mem
    have hD'N : D ∩ π.quotP G ∈ (M.extend P hGP).carrier :=
      TransitiveModel.inter_mem (hsub hDM) (π.quotP_mem hG)
    obtain ⟨r, hrH, hrD'⟩ := hH.meets_dense _ hD'N fun q hq => by
      obtain ⟨q', hq', hq'q, hq'D⟩ := hdense q hq
      exact ⟨q', ZFSet.mem_inter.mpr ⟨hq'D, hq'⟩, hq'q⟩
    exact ⟨r, hrH, (ZFSet.mem_inter.mp hrD').1⟩

/-- The conditions in `P` of a generic filter on the quotient are in `G`. -/
theorem genOn_subset_of_quotient {H : Set ZFSet.{u}} (hH : IsGeneric (π.quotient hG) H) :
    genOn P H ⊆ genOn P G := fun p hp => by
  have hpQ : p ∈ π.quotP G := hH.subset hp.2
  have hfp := (π.mem_quotP.mp hpQ).2
  rw [π.f_id p hp.1] at hfp
  exact ⟨hp.1, hfp⟩

/-- A generic filter on the quotient has the same conditions in `P` as `G`: `H_P = G_P`. -/
theorem genOn_eq_of_quotient {H : Set ZFSet.{u}} (hH : IsGeneric (π.quotient hG) H) :
    genOn P H = genOn P G :=
  generic_eq_of_subset (π.isGeneric_genOn (π.quotient_generic_isGeneric hG hH))
    (π.isGeneric_genOn hG).toIsFilter (π.genOn_subset_of_quotient hG hH)

end Projection

end Converse

section Stage

open ProperIteration

variable {M : CTM.{u}} {S : CSIterSpec M (aleph2In M.carrier)} {G : Set ZFSet.{u}}

/-- **The quotient at a stage, both directions.** `stage_quotient_generic` with the converse:
every filter `H` generic over the stage model on the quotient `Q` is generic over `M` on the
last poset and has the same part `upTo α H = upTo α G` below the stage. -/
theorem stage_quotient_generic' (hG : IsGeneric (csIterPoset M S (ZFSet.mem_insert _ _)) G)
    {α : ZFSet.{u}} (hα : α ∈ aleph2In M.carrier) :
    ∃ Q : ForcingPoset (M.extend _ (generic_upTo hG hα)).carrier,
      (Q.P = ZFSet.sep (fun r => restrict r α ∈ G) (csIterPoset M S (ZFSet.mem_insert _ _)).P ∧
        Q.one = ∅ ∧
        (∀ a b, Q.Le a b ↔ a ∈ Q.P ∧ b ∈ Q.P ∧
          (csIterPoset M S (ZFSet.mem_insert _ _)).Le a b) ∧
        IsGeneric Q G) ∧
      ∀ H : Set ZFSet.{u}, IsGeneric Q H →
        IsGeneric (csIterPoset M S (ZFSet.mem_insert _ _)) H ∧
          ProperIteration.upTo (S := S) α H = ProperIteration.upTo (S := S) α G :=
  let π := csIterProjection S (ZFSet.mem_insert_of_mem _ hα) (ZFSet.mem_insert _ _)
    (isOrdinal_aleph2In.isTransitive _ hα)
  ⟨π.quotient hG, ⟨rfl, rfl, fun _ _ => π.quotient_le_iff hG, π.quotient_isGeneric hG⟩,
    fun _ hH => ⟨π.quotient_generic_isGeneric hG hH, π.genOn_eq_of_quotient hG hH⟩⟩

end Stage

end ForcingToolkit.CTM

end
