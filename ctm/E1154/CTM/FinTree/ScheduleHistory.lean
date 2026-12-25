/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/ScheduleHistory.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.LocalKeep
public import TopologyByExample.Forcing.Internal.DependentChoice
import Mathlib.Data.Set.Finite.Range

/-!
# Finite histories for simultaneous tree fusion

Each support is assigned natural number indices. Before stage n we protect
the coordinates indexed below n in some earlier assignment. Only finitely
many coordinates can be protected at one stage.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterSchedule

open TopologyByExample.Forcing.TreeIterFusion

variable {N : Set ZFSet.{u}} [TransitiveModel N] {β u h h' n : ZFSet.{u}}

/-- Internal relations pairing each index with at most one coordinate. -/
def rows (N : Set ZFSet.{u}) [TransitiveModel N] (β : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun f ↦ ∀ ξ ∈ β, ∀ η ∈ β, ∀ k ∈ ZFSet.omega,
    ZFSet.pair ξ k ∈ f → ZFSet.pair η k ∈ f → ξ = η)
    (TransitiveModel.powersetIn N (ZFSet.prod β ZFSet.omega))

theorem rows_mem (hβ : β ∈ N) : rows N β ∈ N := by
  have ht := TransitiveModel.trans (M := N)
  have he := TransitiveModel.nonempty (M := N)
  have hw : ZFSet.omega.{u} ∈ N := TransitiveModel.omega_mem
  unfold rows
  refine TransitiveModel.sep_mem_of_definable ?_
    (TransitiveModel.powersetIn_mem (TransitiveModel.prod_mem hβ hw))
  exact (Delta0Pred.ball_const ht hβ (Delta0Pred.ball_const ht hβ (Delta0Pred.ball_const ht hw
    ((Delta0Pred.pair_mem ht he 2 0 3).imp
      ((Delta0Pred.pair_mem ht he 1 0 3).imp (Delta0Pred.eq he 2 1)))))).toDefinable

/-- A coordinate active now and indexed below n somewhere in the finite history. -/
def Marked (h n u ξ : ZFSet.{u}) : Prop :=
  ξ ∈ dom u ∧ ∃ f ∈ ran h, ∃ k ∈ n, ZFSet.pair ξ k ∈ f

theorem marked_def :
    DefinablePred N (fun ρ ↦ Marked (ρ 0) (ρ 1) (ρ 2) (ρ 3)) :=
  ((PureDelta0.mem_dom 3 2).and
    (PureDelta0.bex_ran 0 (PureDelta0.bex 2 (PureDelta0.pair_mem 5 0 1)))).toDefinablePred

/-- A successor history retains all earlier rows and includes one for the current support. -/
def Records (u h h' : ZFSet.{u}) : Prop :=
  ran h ⊆ ran h' ∧ ∃ f ∈ ran h', ∀ ξ ∈ dom u, ∃ k ∈ ZFSet.omega, ZFSet.pair ξ k ∈ f

theorem records_def : Definable3 N Records := by
  have hw : ZFSet.omega.{u} ∈ N := TransitiveModel.omega_mem
  have h := ((PureDelta0.ball_ran 2 (PureDelta0.bex_ran 4 (PureDelta0.eq 1 0))).and
    (PureDelta0.bex_ran 3 (PureDelta0.ball_dom 2
      (PureDelta0.bex 2 (PureDelta0.pair_mem 1 0 2))))).toDefinablePred (M := N)
  refine (h.spec hw).of_iff fun ρ _ ↦ and_congr_left fun _ ↦ ?_
  simp only [envCons_zero, envCons_succ]
  exact ⟨fun h _ hx ↦ by obtain ⟨_, he, rfl⟩ := h _ hx; exact he, fun h x hx ↦ ⟨x, h hx, rfl⟩⟩

theorem record_support (hβ : β ∈ N) (hs : dom u ⊆ β)
    (hc : IsCountableIn N (dom u)) (hh : h ∈ finSeqs (rows N β)) :
    ∃ h' ∈ finSeqs (rows N β), Records u h h' := by
  obtain ⟨f, hf, hF, hi⟩ := hc
  have hr : f ∈ rows N β := by
    refine ZFSet.mem_sep.mpr ⟨(TransitiveModel.mem_powersetIn
      (TransitiveModel.prod_mem hβ TransitiveModel.omega_mem)).mpr ⟨hf, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨ξ, hξ, k, hk, rfl⟩ := ZFSet.mem_prod.mp (hF.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hs hξ, hk⟩
    intro ξ _ η _ k hk hξ hη
    exact hi ξ (ZFSet.pair_mem_prod.mp (hF.1 hξ)).1 η
      (ZFSet.pair_mem_prod.mp (hF.1 hη)).1 k hk hξ hη
  refine ⟨consFinSeq f h, consFinSeq_mem_finSeqs hr hh, ?_, f,
    mem_ran.mpr ⟨_, ZFSet.mem_insert _ _⟩, ?_⟩
  · obtain ⟨m, hm, hx⟩ := mem_finSeqs.mp hh
    have hd : dom h ∈ ZFSet.omega := (dom_eq_of_isFunc hx).symm ▸ hm
    intro g hg
    obtain ⟨k, hk⟩ := mem_ran.mp hg
    exact mem_ran.mpr ⟨insert k k, (mem_consFinSeq
      ⟨dom h, hd, (isFunction_of_isFunc hx).isFunc_dom_ran⟩).mpr (.inr ⟨k, g, hk, rfl⟩)⟩
  intro ξ hξ
  obtain ⟨k, hk, -⟩ := hF.2 ξ hξ
  exact ⟨k, (ZFSet.pair_mem_prod.mp (hF.1 hk)).2, hk⟩

/-- Each stage requires preservation at only finitely many coordinates. -/
theorem finite_marked (hs : dom u ⊆ β) (hh : h ∈ finSeqs (rows N β)) (n : ℕ) :
    {ξ | Marked h (zfNat n) u ξ}.Finite := by
  obtain ⟨m, hm, hf⟩ := mem_finSeqs.mp hh
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hm
  let X := {ξ | Marked h (zfNat n) u ξ}
  have hex (x : X) : ∃ z : Fin k × Fin n,
      ZFSet.pair x.val (zfNat z.2.val) ∈ apply h (zfNat z.1.val) := by
    obtain ⟨_, f, hr, j, hj, hx⟩ := x.property
    obtain ⟨i, hi⟩ := mem_ran.mp hr
    have hi' := (ZFSet.pair_mem_prod.mp (hf.1 hi)).1
    obtain ⟨a, rfl⟩ := mem_omega_iff.mp
      (isOrdinal_omega.isTransitive _ (zfNat_mem_omega k) hi')
    obtain ⟨b, rfl⟩ := mem_omega_iff.mp
      (isOrdinal_omega.isTransitive _ (zfNat_mem_omega n) hj)
    refine ⟨(⟨a, zfNat_mem_iff.mp hi'⟩, ⟨b, zfNat_mem_iff.mp hj⟩), ?_⟩
    exact (apply_eq_of_mem (isFunction_of_isFunc hf) hi).symm ▸ hx
  choose e he using hex
  have hi : Function.Injective e := by
    intro x y hxy
    have hr := apply_mem_codomain hf (zfNat_mem_iff.mpr (e y).1.isLt)
    have hx := he x
    rw [hxy] at hx
    exact Subtype.ext ((ZFSet.mem_sep.mp hr).2 _ (hs x.property.1) _ (hs y.property.1)
      _ (zfNat_mem_omega (e y).2.val) hx (he y))
  exact Set.finite_coe_iff.mp (Finite.of_injective e hi)

end TopologyByExample.Forcing.FinTree.TreeIterSchedule
