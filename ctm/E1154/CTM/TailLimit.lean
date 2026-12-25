/-
Parts adapted from DRMacIver/topology-by-example@bc1c08a
`Forcing/TreeIteration/ScheduleFusion.lean` (Copyright (c) 2026 David R. MacIver, Apache 2.0),
through WP2's port `E1154/CTM/FinTree/ScheduleFusion.lean`. Modified 2026 for
Javilop/erdos-1154-lean-full (WP3).
-/
import E1154.CTM.FinTree.ScheduleFusion

/-!
# Fusion with round requirements that see the schedule (WP3, for TailGeneric)

The limit of the paper's §5.3 (step 3). `FinTree.treeIter_fusion_meet` (topology-by-example's
`ScheduleFusion`) meets requirements `R n q` that are monotone in `q`; the table form needs
round requirements that are not monotone (readings of the trees of the current condition), and
that act on the coordinates the schedule is about to protect (activation). Here the requirement
of round `n` is a definable relation `R n u h q h'` of the condition `u` before the round, the
schedule history `h` before and `h'` after it, and the condition `q` after it. So it can
activate the coordinates newly marked by `h'` at round `n + 1`, which round `n` does not keep
yet, and it is not asked to be monotone.

`treeIter_fusion_rounds` returns the whole internal fusion sequence (a member of `M`), the
histories, the facts of every round (`StepR`) and a lower bound of the sequence. What the
rounds give the limit (readings, activation) is transferred by the caller.

Search record (26 Dec 2026): copied and adapted from WP2's port of topology-by-example's
`ScheduleFusion` (`Step`, `step_def`, `treeIter_fusion_meet`): the requirement takes the
schedule state, and the conclusion keeps the sequence. Reused as they are: `eventual`,
`treeIterFusion`, `record_support`, `finite_marked`, `exists_sequence_with_state`.
-/

universe u

namespace TopologyByExample.Forcing.FinTree

open TopologyByExample.Forcing.TreeIterFusion

variable [FinTreeIteration.{u}]

namespace TreeIterSchedule

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- A round: refine, meet the round requirement, record the support, keep the marked
coordinates at the level of the round. -/
def StepR (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (n u h q h' : ZFSet.{u}) : Prop :=
  (csIterPoset M (FinTreeIteration.spec M) hβ).Le q u ∧ R n u h q h' ∧ Records u h h' ∧
    ∀ ξ ∈ β, Marked h n u ξ →
      ∀ hξ : ξ ∈ aleph2In M.carrier, TreeIterKeep M hξ n q u

theorem stepR_def {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : DefinablePred M.carrier (fun ρ ↦ R (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4))) :
    DefinablePred M.carrier (fun ρ ↦ StepR M hβ R (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  have he := (records_def (N := M.carrier)).reindex (fun | 0 => 1 | 1 => 2 | _ => 4)
  have hm := (marked_def (N := M.carrier)).reindex (fun | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0)
  have hk := (definable_treeIterKeep M hβ).reindex (fun | 0 => 0 | 1 => 1 | 2 => 4 | _ => 2)
  have h := (P.delta0_le 3 1).toDefinable.and (hR.and (he.and
    (DefinablePred.ball_const M.model.trans (csIter_mem_M (FinTreeIteration.spec M) hβ) (hm.imp hk))))
  refine h.of_iff fun ρ _ ↦ and_congr_right fun hle ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun ξ ↦ forall_congr' fun _ ↦ ?_
  exact ⟨fun h hξ ↦ (h hξ).2.2, fun h hξ ↦ ⟨hle, hξ.1, h hξ⟩⟩

/-- A round is in particular a round of `Step` with the trivial requirement. -/
theorem StepR.toStep {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {n u h q h' : ZFSet.{u}} (hs : StepR M hβ R n u h q h') :
    Step M hβ (fun _ _ ↦ True) n u h q h' :=
  ⟨hs.1, trivial, hs.2.2.1, hs.2.2.2⟩

end TreeIterSchedule

open TreeIterSchedule

/-- **Fusion with round requirements that see the schedule.** If every round requirement can
be met while keeping the coordinates marked at that round, there is an internal fusion
sequence meeting all of them, with a lower bound. -/
theorem treeIter_fusion_rounds (M : CTM.{u}) {β p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : DefinablePred M.carrier (fun ρ ↦ R (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)))
    (hs : ∀ (n : ℕ) u h h', (csIterPoset M (FinTreeIteration.spec M) hβ).Le u p →
      h ∈ finSeqs (rows M.carrier β) → h' ∈ finSeqs (rows M.carrier β) → Records u h h' →
      ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q u ∧
        (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), Marked h (zfNat n) u ξ →
          TreeIterKeep M hξ (zfNat n) q u) ∧ R (zfNat n) u h q h') :
    ∃ s ∈ M.carrier, ZFSet.IsFunc ZFSet.omega (csIterPoset M (FinTreeIteration.spec M) hβ).P s ∧
      apply s ∅ = p ∧ ∃ g : ℕ → ZFSet.{u},
        (∀ i : ℕ, StepR M hβ R (zfNat i) (apply s (zfNat i)) (g i) (apply s (zfNat (i+1)))
          (g (i+1))) ∧
        ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q p ∧
          ∀ n ∈ ZFSet.omega, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q (apply s n) := by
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
      ∃ q ∈ A, ∃ h' ∈ B, StepR M hβ R n u h q h' := by
    intro n hn u hu h hh
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨hu, hup⟩ := ZFSet.mem_sep.mp hu
    have hspec := (mem_csIterP (FinTreeIteration.spec M) hβ).mp hu
    obtain ⟨h', hh', hrec⟩ := record_support hβM hspec.2.2.1 hspec.2.2.2.1 hh
    obtain ⟨q, hq, hkeep, hr⟩ := hs i u h h' hup hh hh' hrec
    exact ⟨q, ZFSet.mem_sep.mpr ⟨hq.mem_left, hq.trans hup⟩, h', hh', hq, hr, hrec,
      fun ξ _ h hξ ↦ hkeep ξ hξ h⟩
  obtain ⟨s, hsM, hsF, hs0, g, hstep⟩ := exists_sequence_with_state hA hB hpA he
    (R := StepR M hβ R) (stepR_def M hβ hR) ht
  have hF : ZFSet.IsFunc ZFSet.omega P.P s := by
    refine ⟨fun z hz ↦ ?_, hsF.2⟩
    obtain ⟨i, hi, q, hq, rfl⟩ := ZFSet.mem_prod.mp (hsF.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hi, ZFSet.sep_subset hq⟩
  have hd : ∀ n ∈ ZFSet.omega, P.Le (apply s (insert n n)) (apply s n) := by
    intro n hn
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
    exact (hstep i).1
  obtain ⟨q, -, -, hq⟩ := treeIterFusion M hβ hsM hF hd
    (eventual M hβ hF g fun i ↦ (hstep i).toStep M hβ)
  exact ⟨s, hsM, hF, hs0, g, hstep, q, hs0 ▸ hq _ ZFSet.omega_zero, hq⟩

end TopologyByExample.Forcing.FinTree
