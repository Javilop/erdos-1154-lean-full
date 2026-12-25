/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/Schedule.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.ScheduleFusion

/-!
# Ground-model schedules for the countable support tree iteration

The numerical witnesses obtained at successive fusion steps need not be retained
in the history. Once a lower bound is fixed, internal choice recovers them together.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

namespace TreeIterSchedule

variable {M : CTM.{u}} {β p : ZFSet.{u}}
  {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}

omit [FinTreeIteration.{u}] in
theorem exists_bound_def (hR : Definable3 M.carrier R) :
    Definable2 M.carrier (fun n q ↦ ∃ b ∈ ZFSet.omega, R n b q) :=
  DefinablePred.bex_const M.model.trans TransitiveModel.omega_mem
    (hR.reindex (fun | 0 => 1 | 1 => 0 | _ => 2))

omit [FinTreeIteration.{u}] in
/-- Choose all numerical witnesses simultaneously in the ground model. -/
theorem witnesses (hR : Definable3 M.carrier R) (hp : p ∈ M.carrier)
    (h : ∀ n ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, R n b p) :
    ∃ w ∈ omegaFunsIn M.carrier, ∀ n ∈ ZFSet.omega, R n (apply w n) p := by
  have hw : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hd : Definable2 M.carrier (fun n b ↦ R n b p) :=
    (hR.reindex (fun | 0 => 1 | 1 => 2 | _ => 0)).spec hp
  obtain ⟨w, hwM, hf, hs⟩ := exists_selector_of_definable hw hw hd h
  exact ⟨w, mem_omegaFunsIn.mpr ⟨hwM, hf⟩, hs⟩

end TreeIterSchedule

open TreeIterSchedule

/-- All requirements can be met with a single ground-model schedule when the
individual numerical bounds can be chosen under arbitrary finite protection. -/
theorem treeIter_schedule (M : CTM.{u}) {β p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (hR : Definable3 M.carrier R)
    (hm : ∀ n ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega, ∀ q r,
      (csIterPoset M (FinTreeIteration.spec M) hβ).Le r q → R n b q → R n b r)
    (hs : ∀ (n : ℕ) u, (csIterPoset M (FinTreeIteration.spec M) hβ).Le u p →
      ∀ F : Finset ZFSet.{u}, (∀ ξ ∈ F, ξ ∈ dom u) →
      ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q u ∧
        (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F → TreeIterKeep M hξ (zfNat n) q u) ∧
          ∃ b ∈ ZFSet.omega, R (zfNat n) b q) :
    ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q p ∧
      ∃ w ∈ omegaFunsIn M.carrier, ∀ n ∈ ZFSet.omega, R n (apply w n) q := by
  obtain ⟨q, hq, h⟩ := treeIter_fusion_meet M hβ hp (exists_bound_def hR)
    (fun n hn a c hle ⟨b, hb, hr⟩ ↦ ⟨b, hb, hm n hn b hb a c hle hr⟩) hs
  exact ⟨q, hq, witnesses hR (M.model.trans (csIterPoset M (FinTreeIteration.spec M) hβ).P_mem
    hq.mem_left) h⟩

/-- Every generic through p contains a stronger condition witnessing a ground-model
schedule for all the requirements. -/
theorem treeIter_schedule_generic (M : CTM.{u}) {β p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (FinTreeIteration.spec M) hβ) G) (hp : p ∈ G)
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (hR : Definable3 M.carrier R)
    (hm : ∀ n ∈ ZFSet.omega, ∀ b ∈ ZFSet.omega, ∀ q r,
      (csIterPoset M (FinTreeIteration.spec M) hβ).Le r q → R n b q → R n b r)
    (hs : ∀ (n : ℕ) u, (csIterPoset M (FinTreeIteration.spec M) hβ).Le u p →
      ∀ F : Finset ZFSet.{u}, (∀ ξ ∈ F, ξ ∈ dom u) →
      ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q u ∧
        (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F → TreeIterKeep M hξ (zfNat n) q u) ∧
          ∃ b ∈ ZFSet.omega, R (zfNat n) b q) :
    ∃ q ∈ G, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q p ∧
      ∃ w ∈ omegaFunsIn M.carrier, ∀ n ∈ ZFSet.omega, R n (apply w n) q := by
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  have hd : Definable1 M.carrier (fun q ↦ ∀ n ∈ ZFSet.omega, ∃ b ∈ ZFSet.omega, R n b q) :=
    DefinablePred.ball_const M.model.trans TransitiveModel.omega_mem (exists_bound_def hR)
  obtain ⟨q, hq, h, hle⟩ := hG.meets_definable_denseBelow hp hd fun v hv hvp ↦ by
    obtain ⟨r, hr, w, hw, hs'⟩ := treeIter_schedule M hβ hv hR hm
      (fun n u huv ↦ hs n u (huv.trans hvp))
    exact ⟨r, hr.mem_left, hr, fun n hn ↦
      ⟨_, apply_mem_codomain (mem_omegaFunsIn.mp hw).2 hn, hs' n hn⟩⟩
  exact ⟨q, hq, hle, witnesses hR (M.model.trans P.P_mem hle.mem_left) h⟩

end TopologyByExample.Forcing.FinTree
