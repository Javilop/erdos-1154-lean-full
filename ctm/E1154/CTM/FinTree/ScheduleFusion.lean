/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
Modified 2026 for Javilop/erdos-1154-lean-full (WP2): ported from
DRMacIver/topology-by-example@bc1c08a `Forcing/TreeIteration/ScheduleFusion.lean` to the class
`FinTreeIteration` (see `E1154/CTM/FinTree/Basic.lean`), in the namespace
`TopologyByExample.Forcing.FinTree`; the mathematics is unchanged.
-/
module

public import E1154.CTM.FinTree.ScheduleHistory
public import TopologyByExample.Forcing.TreeIteration.ScheduleChoice
public import E1154.CTM.FinTree.Fusion
public import E1154.CTM.FinTree.LocalKeep

/-!
# Meeting a definable sequence of requirements by tree iteration fusion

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

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- Transition between conditions with finite histories of earlier support indices. -/
def Step (R : ZFSet.{u} → ZFSet.{u} → Prop) (n u h q h' : ZFSet.{u}) : Prop :=
  (csIterPoset M (FinTreeIteration.spec M) hβ).Le q u ∧ R n q ∧ Records u h h' ∧
    ∀ ξ ∈ β, Marked h n u ξ →
      ∀ hξ : ξ ∈ aleph2In M.carrier, TreeIterKeep M hξ n q u

theorem step_def {R : ZFSet.{u} → ZFSet.{u} → Prop} (hR : Definable2 M.carrier R) :
    DefinablePred M.carrier (fun ρ ↦ Step M hβ R (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  have hr := hR.reindex (fun | 0 => 0 | _ => 3)
  have he := (records_def (N := M.carrier)).reindex (fun | 0 => 1 | 1 => 2 | _ => 4)
  have hm := (marked_def (N := M.carrier)).reindex (fun | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0)
  have hk := (definable_treeIterKeep M hβ).reindex (fun | 0 => 0 | 1 => 1 | 2 => 4 | _ => 2)
  have h := (P.delta0_le 3 1).toDefinable.and (hr.and (he.and
    (DefinablePred.ball_const M.model.trans (csIter_mem_M (FinTreeIteration.spec M) hβ) (hm.imp hk))))
  refine h.of_iff fun ρ _ ↦ and_congr_right fun hle ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun ξ ↦ forall_congr' fun _ ↦ ?_
  exact ⟨fun h hξ ↦ (h hξ).2.2, fun h hξ ↦ ⟨hle, hξ.1, h hξ⟩⟩

/-- Every active coordinate is eventually protected. -/
theorem eventual {R : ZFSet.{u} → ZFSet.{u} → Prop} {seq : ZFSet.{u}}
    (hF : ZFSet.IsFunc ZFSet.omega (csIterPoset M (FinTreeIteration.spec M) hβ).P seq)
    (g : ℕ → ZFSet.{u}) (h : ∀ i : ℕ, Step M hβ R (zfNat i) (apply seq (zfNat i))
      (g i) (apply seq (zfNat (i+1))) (g (i+1)))
    (ξ : ZFSet.{u}) (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ)
    (hi : ξ ∈ dom (apply seq (zfNat i))) :
    ∃ N : ℕ, ∀ n ≥ N, TreeIterKeep M hξ (zfNat n)
      (apply seq (zfNat (n+1))) (apply seq (zfNat n)) := by
  have hξβ := ((mem_csIterP (FinTreeIteration.spec M) hβ).mp
    (apply_mem_codomain hF (zfNat_mem_omega i))).2.2.1 hi
  obtain ⟨f, hf, hfi⟩ := (h i).2.2.1.2
  obtain ⟨k, hk, hfk⟩ := hfi ξ hi
  obtain ⟨j, rfl⟩ := mem_omega_iff.mp hk
  have hr (n) (hn : i+1 ≤ n) : f ∈ ran (g n) := by
    induction n, hn using Nat.le_induction with
    | base => exact hf
    | succ k _ ih => exact (h k).2.2.1.1 ih
  have hd (n) (hn : i ≤ n) : ξ ∈ dom (apply seq (zfNat n)) := by
    induction n, hn using Nat.le_induction with
    | base => exact hi
    | succ k _ ih => exact ((csIterPoset_le_iff (FinTreeIteration.spec M) hβ).mp (h k).1).2.2.1 ih
  refine ⟨max (i+1) (j+1), fun n hn ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
  exact (h n).2.2.2 ξ hξβ
    ⟨hd n ((Nat.le_succ i).trans h₁), f, hr n h₁, _, zfNat_mem_iff.mpr h₂, hfk⟩ hξ

end TreeIterSchedule

open TreeIterSchedule

/-- A definable sequence of downward closed requirements can be met simultaneously
when each is attainable while protecting any prescribed finite set at its own level. -/
theorem treeIter_fusion_meet (M : CTM.{u}) {β p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    {R : ZFSet.{u} → ZFSet.{u} → Prop} (hR : Definable2 M.carrier R)
    (hm : ∀ n ∈ ZFSet.omega, ∀ q r, (csIterPoset M (FinTreeIteration.spec M) hβ).Le r q →
      R n q → R n r)
    (hs : ∀ (n : ℕ) u, (csIterPoset M (FinTreeIteration.spec M) hβ).Le u p →
      ∀ F : Finset ZFSet.{u}, (∀ ξ ∈ F, ξ ∈ dom u) →
      ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q u ∧
        (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F → TreeIterKeep M hξ (zfNat n) q u) ∧
          R (zfNat n) q) :
    ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q p ∧ ∀ n ∈ ZFSet.omega, R n q := by
  classical
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  let A := ZFSet.sep (fun u ↦ P.Le u p) P.P
  let B := finSeqs (rows M.carrier β)
  have hβM := csIter_mem_M (FinTreeIteration.spec M) hβ
  have hA : A ∈ M.carrier := by
    have h : Definable1 M.carrier (fun u ↦ P.Le u p) :=
      ((P.delta0_le 1 0).spec (M.model.trans P.P_mem hp)).toDefinable
    exact TransitiveModel.sep_mem_of_definable h P.P_mem
  have hB : B ∈ M.carrier := finSeqs_mem_of_mem (rows_mem hβM)
  have hpA : p ∈ A := ZFSet.mem_sep.mpr ⟨hp, .refl hp⟩
  have he : (∅ : ZFSet.{u}) ∈ B := mem_finSeqs.mpr ⟨∅, ZFSet.omega_zero,
    fun _ h ↦ (ZFSet.notMem_empty _ h).elim, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
  have ht : ∀ n ∈ ZFSet.omega, ∀ u ∈ A, ∀ h ∈ B,
      ∃ q ∈ A, ∃ h' ∈ B, Step M hβ R n u h q h' := by
    intro n hn u hu h hh
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨hu, hup⟩ := ZFSet.mem_sep.mp hu
    have hspec := (mem_csIterP (FinTreeIteration.spec M) hβ).mp hu
    obtain ⟨h', hh', hrec⟩ := record_support hβM hspec.2.2.1 hspec.2.2.2.1 hh
    have hf := finite_marked hspec.2.2.1 hh i
    obtain ⟨q, hq, hkeep, hr⟩ := hs i u hup hf.toFinset
      (fun _ hx ↦ (hf.mem_toFinset.mp hx).1)
    exact ⟨q, ZFSet.mem_sep.mpr ⟨hq.mem_left, hq.trans hup⟩, h', hh', hq, hr, hrec,
      fun ξ _ h hξ ↦ hkeep ξ hξ (hf.mem_toFinset.mpr h)⟩
  obtain ⟨s, hsM, hsF, hs0, g, hstep⟩ := exists_sequence_with_state hA hB hpA he
    (R := Step M hβ R) (step_def M hβ hR) ht
  have hF : ZFSet.IsFunc ZFSet.omega P.P s := by
    refine ⟨fun z hz ↦ ?_, hsF.2⟩
    obtain ⟨i, hi, q, hq, rfl⟩ := ZFSet.mem_prod.mp (hsF.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hi, ZFSet.sep_subset hq⟩
  have hd : ∀ n ∈ ZFSet.omega, P.Le (apply s (insert n n)) (apply s n) := by
    intro n hn
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
    exact (hstep i).1
  obtain ⟨q, -, -, hq⟩ := treeIterFusion M hβ hsM hF hd (eventual M hβ hF g hstep)
  refine ⟨q, hs0 ▸ hq _ ZFSet.omega_zero, fun n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
  exact hm _ hn _ q (hq _ (zfNat_mem_omega (i+1))) (hstep i).2.1

end TopologyByExample.Forcing.FinTree
