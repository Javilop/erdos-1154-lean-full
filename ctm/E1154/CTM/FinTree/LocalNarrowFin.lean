/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license as described in the file LICENSE.
Adapted from DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/LocalNarrow.lean`
(`narrow_fibre`, Apache-2.0, Copyright (c) 2026 David R. MacIver), with `narrowFin` in place of
`narrow`.
-/
module

public import E1154.CTM.FinTree.LocalFibre

/-!
# Narrowing a predense antichain in a generic fibre, finite form

`narrowFin_fibre` is topology-by-example's `narrow_fibre` for the class `FinTreeIteration`:
at a successor stage, the evaluated antichain is narrowed by `narrowFin`. The members compatible
with the refinement form a finite set `B` of the initial extension, and their indices lie in a
countable set `C` of the ground model (properness of the initial segment). There is no bound on
colours: `narrowFin` gives none.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterLocal

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

variable {M : CTM.{u}} {ξ : ZFSet.{u}} {hξ : ξ ∈ aleph2In M.carrier}
  {G : Set ZFSet.{u}} {p A : ZFSet.{u}}

/-- Narrow the evaluated antichain by `narrowFin`; properness of the initial segment gives a
ground-model countable set covering the compatible indices. -/
theorem narrowFin_fibre (hG : IsGeneric (prev M hξ) G)
    (hp : p ∈ (succPoset M hξ).P) (hdp : ξ ∈ dom p) (hgp : restrict p ξ ∈ G)
    (hA : A ∈ M.carrier) (ha : (succPoset M hξ).IsAntichain A)
    (hd : ∀ a ∈ A, ξ ∈ dom a) (n : ℕ) :
    ∃ S, FinTreeIteration.leAt (M.extend _ hG).carrier (zfNat n) S (val G (apply p ξ)) ∧
      ∃ B ∈ (M.extend _ hG).carrier, IsFiniteIn (M.extend _ hG).carrier B ∧
      ∃ C ∈ M.carrier, IsCountableIn M.carrier C ∧ C ⊆ A ∧
        ∀ a ∈ A, restrict a ξ ∈ G →
          ((stage M hξ).eval hG).Compat S (val G (apply a ξ)) →
            a ∈ C ∧ val G (apply a ξ) ∈ B := by
  let N := (M.extend _ hG).carrier
  have : TransitiveModel N := (M.extend _ hG).model
  have hT := eval_last hG hp hdp hgp
  have hanti := fibre_antichain hG ha hd
  rw [FinTreeIteration.eval M hξ hG] at hT hanti
  obtain ⟨S, hS, B, hB, hfin, hf⟩ :=
    FinTreeIteration.narrowFin hT n (fibre_mem hG hA ha.1 hd) hanti
  have hsubB : dom (graph G ξ A B) ⊆ A := by
    intro a ha
    obtain ⟨_, h⟩ := mem_dom.mp ha
    exact (mem_graph.mp h).1
  obtain ⟨U, hU, hu, hub⟩ := FinTreeIteration.countable_cover M hξ hG hA
    (dom_mem (graph_mem hG hA ha.1 hd hB)) hsubB
    (countable_dom hG hA ha hd hB (isCountableIn_of_isFiniteIn hB hfin))
  have hC : U ∩ A ∈ M.carrier := TransitiveModel.inter_mem hU hA
  refine ⟨S, hS, B, hB, hfin, U ∩ A, hC,
    isCountableIn_of_subset hC hU (fun _ h ↦ (ZFSet.mem_inter.mp h).1) hu,
    fun _ h ↦ (ZFSet.mem_inter.mp h).2, ?_⟩
  intro a haA hg hcomp
  rw [FinTreeIteration.eval M hξ hG] at hcomp
  have hb := hf _ ((mem_fibre hG ha.1 hd).mpr ⟨a, haA, hg, rfl⟩) hcomp
  exact ⟨ZFSet.mem_inter.mpr ⟨hub (mem_dom.mpr ⟨_, mem_graph.mpr ⟨haA, hb, hg, rfl⟩⟩), haA⟩, hb⟩

end TopologyByExample.Forcing.FinTree.TreeIterLocal
