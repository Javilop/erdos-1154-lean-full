/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/FusionAssembly.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.FusionGood

/-!
# Assembling the common extension in the ground model

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterFusion

open TopologyByExample.Forcing.TreeIterFusion

private theorem restrict_twice {p ξ β : ZFSet.{u}} (h : ξ ⊆ β) :
    restrict (restrict p β) ξ = restrict p ξ := by
  ext z
  rw [mem_restrict, mem_restrict, mem_restrict]
  refine ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, ?_⟩, a.2⟩⟩
  obtain ⟨x, hx, v, heq⟩ := a.2
  exact ⟨x, h hx, v, heq⟩

/-- Pointwise uniform extension of the active coordinates gives a single common extension
in the ground model, with precisely the union of the given supports. -/
theorem assemble {M : CTM.{u}} {κ : ZFSet.{u}} (S : CSIterSpec M κ)
    {α R : ZFSet.{u}} (hα : α ∈ insert κ κ) (hRM : R ∈ M.carrier)
    (hR : R ⊆ (csIterPoset M S hα).P) (hc : IsCountableIn M.carrier (dom (ZFSet.sUnion R)))
    (hg : ∀ ξ ∈ dom (ZFSet.sUnion R), ∃ τ, Good (csIterPoset M S hα) R ξ τ) :
    ∃ q ∈ (csIterPoset M S hα).P, dom q = dom (ZFSet.sUnion R) ∧
      ∀ p ∈ R, (csIterPoset M S hα).Le q p := by
  let D := dom (ZFSet.sUnion R)
  let P := csIterPoset M S hα
  have hDM : D ∈ M.carrier := dom_mem (TransitiveModel.sUnion_mem hRM)
  have hsub (p) (hp : p ∈ R) : dom p ⊆ D := by
    intro ξ hξ
    obtain ⟨τ, hτ⟩ := mem_dom.mp hξ
    exact mem_dom.mpr ⟨τ, ZFSet.mem_sUnion.mpr ⟨p, hp, hτ⟩⟩
  have hDα : D ⊆ α := by
    intro ξ hξ
    obtain ⟨τ, hτ⟩ := mem_dom.mp hξ
    obtain ⟨p, hp, hpr⟩ := ZFSet.mem_sUnion.mp hτ
    exact ((mem_csIterP S hα).mp (hR hp)).2.2.1 (mem_dom.mpr ⟨τ, hpr⟩)
  obtain ⟨q, hq, hF, hd, hgood⟩ := choose P hRM hDM hg
  have hprefix (β : ZFSet.{u}) (hβ : β ∈ insert κ κ) (hβα : β ⊆ α) :
      restrict q β ∈ P.P ∧ Below P R β (restrict q β) := by
    induction β using ZFSet.inductionOn with
    | h β ih =>
      have hβo := csIter_isOrdinal S hβ
      have hu (ξ) (hξ : ξ ∈ β) (hξD : ξ ∈ D) : ∃ u ∈ P.P,
          restrict q ξ = restrict u ξ ∧ ZFSet.pair ξ (apply q ξ) ∈ u ∧
          Below P R (insert ξ ξ) u := by
        obtain ⟨hr, hb⟩ := ih ξ hξ (ZFSet.mem_insert_of_mem _ (csIter_subset_kappa S hβ hξ))
          (fun _ hx => hβα (hβo.isTransitive _ hξ hx))
        exact hgood ξ hξD _ hr (restrict_twice (fun _ h => h)).symm hb
      have hresM := restrict_mem hq (csIter_mem_M S hβ)
      have hresD : dom (restrict q β) ⊆ D := by
        rw [dom_restrict, hd]
        exact fun _ h => (ZFSet.mem_inter.mp h).1
      have hresP : restrict q β ∈ P.P := by
        refine (mem_csIterP S hα).mpr ⟨hresM, isFunction_restrict hF,
          fun _ h => hDα (hresD h), isCountableIn_of_subset (dom_mem hresM) hDM hresD hc,
          fun ξ hξα hξ => ?_⟩
        have hξD := hresD hξ
        rw [dom_restrict] at hξ
        obtain ⟨hξq, hξβ⟩ := ZFSet.mem_inter.mp hξ
        obtain ⟨u, huP, heq, hpair, _⟩ := hu ξ hξβ hξD
        have huS := (mem_csIterP S hα).mp huP
        rw [apply_restrict hF hξq hξβ, restrict_twice (hβo.isTransitive _ hξβ), heq,
          ← apply_eq_of_mem huS.2.1 hpair]
        exact huS.2.2.2.2 ξ hξα (mem_dom.mpr ⟨_, hpair⟩)
      refine ⟨hresP, fun p hp => ?_⟩
      have hpP := (csIter_le_restrict_self S hβ hα hβα (hR hp)).mem_right
      refine (csIterPoset_le_iff S hα).mpr
        ⟨hresP, hpP, fun ξ hξ => ?_, fun ξ hξα hξ => ?_⟩
      · rw [dom_restrict] at hξ
        obtain ⟨hξp, hξβ⟩ := ZFSet.mem_inter.mp hξ
        rw [dom_restrict, hd]
        exact ZFSet.mem_inter.mpr ⟨hsub p hp hξp, hξβ⟩
      · rw [dom_restrict] at hξ
        obtain ⟨hξp, hξβ⟩ := ZFSet.mem_inter.mp hξ
        have hξD := hsub p hp hξp
        have hξq : ξ ∈ dom q := hd.symm ▸ hξD
        obtain ⟨u, huP, heq, hpair, hb⟩ := hu ξ hξβ hξD
        have hpF := ((mem_csIterP S hα).mp (hR hp)).2.1
        have huF := ((mem_csIterP S hα).mp huP).2.1
        have hξs : ξ ∈ insert ξ ξ := ZFSet.mem_insert _ _
        have hle := ((csIterPoset_le_iff S hα).mp (hb p hp)).2.2.2 ξ hξα
          (by rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hξp, hξs⟩)
        rw [apply_restrict hpF hξp hξs] at hle
        rw [apply_restrict hpF hξp hξβ, apply_restrict hF hξq hξβ,
          restrict_twice (hβo.isTransitive _ hξβ), heq, ← apply_eq_of_mem huF hpair]
        exact hle
  obtain ⟨hP, hb⟩ := hprefix α hα (fun _ h => h)
  refine ⟨_, hP, ?_, fun p hp => ?_⟩
  · rw [dom_restrict, hd]
    ext ξ
    rw [ZFSet.mem_inter]
    exact ⟨fun h => h.1, fun h => ⟨h, hDα h⟩⟩
  · have heq : restrict p α = p := by
      ext z
      rw [mem_restrict]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      obtain ⟨ξ, τ, rfl⟩ := ((mem_csIterP S hα).mp (hR hp)).2.1.1 z h
      exact ⟨ξ, hDα (hsub p hp (mem_dom.mpr ⟨τ, h⟩)), τ, rfl⟩
    simpa only [heq] using hb p hp

end TopologyByExample.Forcing.FinTree.TreeIterFusion
