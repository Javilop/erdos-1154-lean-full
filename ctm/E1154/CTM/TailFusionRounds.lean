/-
Parts adapted from DRMacIver/topology-by-example@bc1c08a
`Forcing/TreeIteration/ScheduleChoice.lean`, `Forcing/TreeIteration/ScheduleHistory.lean` and
`Forcing/TreeIteration/ScheduleFusion.lean` (Copyright (c) 2026 David R. MacIver, Apache 2.0), the
last two through WP2's ports `E1154/CTM/FinTree/ScheduleHistory.lean` and
`E1154/CTM/FinTree/ScheduleFusion.lean` and WP3's `E1154/CTM/TailLimit.lean`. Modified 2026 for
Javilop/erdos-1154-lean-full (WP3b).
-/
import E1154.CTM.TailLimit
import E1154.CTM.TailFusionCanon

/-!
# Fusion rounds with clean histories and the canonical limit (WP3b, §5.3 step 3)

WP3's `treeIter_fusion_rounds` runs topology-by-example's schedule: before round `n` the
coordinates indexed below `n` in a row of the history are kept at level `n`. For the activation of
the tail coordinates (paper §5.3, step 3: every coordinate is activated when it is first protected)
the rows of the history must only mention coordinates of the conditions already built; otherwise a
coordinate can be protected before it is activated. Here:

* `RowsOK`: a new history only adds rows on the support of the current condition;
* `record_support_rows`: topology-by-example's `record_support`, with `RowsOK`;
* `exists_sequence_with_state_init`: topology-by-example's `exists_sequence_with_state`, with the
  initial state;
* `fusion_rounds_canon`: the rounds with `RowsOK` from the empty history, and the canonical limit
  of `treeIterFusion_canon` (it keeps every coordinate from some round on);
* `rows_dom_of_rounds`: every row of the history after round `i` lies on the support of the
  condition of round `i`.

Search record (26 Dec 2026): topology-by-example's `ScheduleChoice`, `ScheduleHistory`,
`ScheduleFusion` and WP3's `TailLimit` export neither the initial state of the history nor the
form of its new rows. Reused as they are: `StepR`, `stepR_def`, `StepR.toStep`, `eventual`,
`finite_marked`, `rows`, `Records`, `consFinSeq`, `treeIterFusion_canon`. Copied and adapted:
`exists_sequence_with_state`, `record_support`, `treeIter_fusion_rounds`.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel
open TopologyByExample.Forcing.FinTree.TreeIterSchedule

attribute [local instance] iterFinTree

/-! ### Histories with rows on the support -/

/-- The rows of `h'` that are not rows of `h` only mention coordinates of `u`. -/
def RowsOK (u h h' : ZFSet.{u}) : Prop :=
  ∀ f ∈ ran h', f ∈ ran h ∨ ∀ x y, ZFSet.pair x y ∈ f → x ∈ dom u

theorem definable_rowsOK {N : Set ZFSet.{u}} [TransitiveModel N] :
    DefinablePred N (fun ρ ↦ RowsOK (ρ 1) (ρ 2) (ρ 4)) :=
  ((PureDelta0.ball_ran 4 ((PureDelta0.mem_ran 0 3).or
    (PureDelta0.ball_pair_mem 0 (PureDelta0.mem_dom 1 4)))).toDefinablePred).of_iff
    fun _ _ ↦ Iff.rfl

/-- `record_support` with the form of the new row. -/
theorem record_support_rows {N : Set ZFSet.{u}} [TransitiveModel N] {β u h : ZFSet.{u}}
    (hβ : β ∈ N) (hs : dom u ⊆ β) (hc : IsCountableIn N (dom u))
    (hh : h ∈ finSeqs (rows N β)) :
    ∃ h' ∈ finSeqs (rows N β), Records u h h' ∧ RowsOK u h h' := by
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
  obtain ⟨m, hm, hx⟩ := mem_finSeqs.mp hh
  have hd : dom h ∈ ZFSet.omega := (dom_eq_of_isFunc hx).symm ▸ hm
  have hcons : ∀ p, p ∈ consFinSeq f h ↔ p = ZFSet.pair (zfNat.{u} 0) f ∨
      ∃ k v, ZFSet.pair k v ∈ h ∧ p = ZFSet.pair (insert k k) v := fun p ↦
    mem_consFinSeq ⟨dom h, hd, (isFunction_of_isFunc hx).isFunc_dom_ran⟩
  refine ⟨consFinSeq f h, consFinSeq_mem_finSeqs hr hh, ⟨?_, f,
    mem_ran.mpr ⟨_, ZFSet.mem_insert _ _⟩, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨k, hk⟩ := mem_ran.mp hg
    exact mem_ran.mpr ⟨insert k k, (hcons _).mpr (.inr ⟨k, g, hk, rfl⟩)⟩
  · intro ξ hξ
    obtain ⟨k, hk, -⟩ := hF.2 ξ hξ
    exact ⟨k, (ZFSet.pair_mem_prod.mp (hF.1 hk)).2, hk⟩
  · intro g hg
    obtain ⟨a, ha⟩ := mem_ran.mp hg
    rcases (hcons _).mp ha with he | ⟨k, v, hkv, he⟩
    · right
      obtain ⟨-, rfl⟩ := ZFSet.pair_inj.mp he
      intro x y hxy
      exact (ZFSet.pair_mem_prod.mp (hF.1 hxy)).1
    · left
      obtain ⟨-, rfl⟩ := ZFSet.pair_inj.mp he
      exact mem_ran.mpr ⟨k, hkv⟩

/-! ### Dependent choice from a given state -/

/-- Internal dependent choice for a process with an auxiliary state, keeping the initial state. -/
theorem exists_sequence_with_state_init {N : Set ZFSet.{u}} [TransitiveModel N]
    {A B x y : ZFSet.{u}} (hA : A ∈ N) (hB : B ∈ N) (hx : x ∈ A) (hy : y ∈ B)
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : DefinablePred N (fun ρ ↦ R (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)))
    (htot : ∀ n ∈ ZFSet.omega, ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, R n a b c d) :
    ∃ f ∈ N, ZFSet.IsFunc ZFSet.omega A f ∧ apply f ∅ = x ∧
      ∃ g : ℕ → ZFSet.{u}, g 0 = y ∧ ∀ i : ℕ,
        R (zfNat i) (apply f (zfNat i)) (g i) (apply f (zfNat (i+1))) (g (i+1)) := by
  let X := ZFSet.prod A B
  have hX : X ∈ N := TransitiveModel.prod_mem hA hB
  have ht := TransitiveModel.trans (M := N)
  have hn := TransitiveModel.nonempty (M := N)
  have hw : ZFSet.omega.{u} ∈ N := TransitiveModel.omega_mem
  let Q (n z z') := ∃ a ∈ A, ∃ b ∈ B, z = ZFSet.pair a b ∧
    ∃ c ∈ A, ∃ d ∈ B, z' = ZFSet.pair c d ∧ R n a b c d
  have hQ : Definable3 N Q := by
    have h := DefinablePred.bex_const ht hA (DefinablePred.bex_const ht hB
      ((Delta0Pred.isPair ht hn 1 0 3).toDefinable.and
        (DefinablePred.bex_const ht hA (DefinablePred.bex_const ht hB
          ((Delta0Pred.isPair ht hn 1 0 6).toDefinable.and
            (hR.reindex (fun | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 0)))))))
    exact h.of_iff fun _ _ ↦ Iff.rfl
  have htotal : ∀ n ∈ ZFSet.omega, ∀ z ∈ X, ∃ z' ∈ X, Q n z z' := by
    intro n hn z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨c, hc, d, hd, h⟩ := htot _ hn _ ha _ hb
    exact ⟨_, ZFSet.pair_mem_prod.mpr ⟨hc, hd⟩, a, ha, b, hb, rfl, c, hc, d, hd, rfl, h⟩
  obtain ⟨s, hs, hsF, hs0, hsR⟩ := exists_sequence_of_definable hX
    (ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩) hQ htotal
  let First (n a) := ∃ b ∈ B, ∃ z ∈ X, z = ZFSet.pair a b ∧ ZFSet.pair n z ∈ s
  have hd : Definable2 N First := (Delta0Pred.bex_const ht hB (Delta0Pred.bex_const ht hX
    ((Delta0Pred.isPair ht hn 3 1 0).and (Delta0Pred.pair_mem_const ht hn hs 2 0)))).toDefinable
  have hfirst : ∀ n ∈ ZFSet.omega, ∃ a ∈ A, First n a := by
    intro n hn
    have hv := apply_mem_codomain hsF hn
    obtain ⟨a, ha, b, hb, he⟩ := ZFSet.mem_prod.mp hv
    exact ⟨a, ha, b, hb, _, hv, he, pair_apply_mem (isFunction_of_isFunc hsF)
      ((dom_eq_of_isFunc hsF).symm ▸ hn)⟩
  obtain ⟨f, hf, hF, hfs⟩ := exists_selector_of_definable hw hA hd hfirst
  have he (i : ℕ) : ∃ b, apply s (zfNat i) = ZFSet.pair (apply f (zfNat i)) b := by
    obtain ⟨b, -, _, -, he, hz⟩ := hfs _ (zfNat_mem_omega i)
    exact ⟨b, (apply_eq_of_mem (isFunction_of_isFunc hsF) hz).trans he⟩
  choose g hg using he
  have h0 := ZFSet.pair_inj.mp ((hg 0).symm.trans hs0)
  refine ⟨f, hf, hF, h0.1, g, h0.2, fun i ↦ ?_⟩
  obtain ⟨a, -, b, -, ha, c, -, d, -, hc, h⟩ := hsR _ (zfNat_mem_omega i)
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp ((hg i).symm.trans ha)
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp ((hg (i+1)).symm.trans hc)
  exact h

/-! ### The rounds and the canonical limit -/

/-- **Fusion rounds with clean histories.** If every round requirement can be met while keeping
the coordinates marked at that round, there is an internal fusion sequence from `p` meeting all of
them, with histories starting empty whose new rows lie on the current support, and a lower bound
that keeps every coordinate of the sequence from some round on. -/
theorem fusion_rounds_canon (M : CTM.{u}) {β p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (iterSpec M) hβ).P)
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : DefinablePred M.carrier (fun ρ ↦ R (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)))
    (hs : ∀ (n : ℕ) u h h', (csIterPoset M (iterSpec M) hβ).Le u p →
      h ∈ finSeqs (rows M.carrier β) → h' ∈ finSeqs (rows M.carrier β) → Records u h h' →
      ∃ q, (csIterPoset M (iterSpec M) hβ).Le q u ∧
        (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), Marked h (zfNat n) u ξ →
          TreeIterKeep M hξ (zfNat n) q u) ∧ R (zfNat n) u h q h') :
    ∃ s ∈ M.carrier, ZFSet.IsFunc ZFSet.omega (csIterPoset M (iterSpec M) hβ).P s ∧
      apply s ∅ = p ∧ ∃ g : ℕ → ZFSet.{u}, g 0 = ∅ ∧
        (∀ i : ℕ, StepR M hβ R (zfNat i) (apply s (zfNat i)) (g i) (apply s (zfNat (i+1)))
          (g (i+1)) ∧ RowsOK (apply s (zfNat i)) (g i) (g (i+1))) ∧
        ∃ q ∈ (csIterPoset M (iterSpec M) hβ).P, dom q = dom (ZFSet.sUnion (ran s)) ∧
          (∀ n ∈ ZFSet.omega, (csIterPoset M (iterSpec M) hβ).Le q (apply s n)) ∧
          ∀ ξ (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ), ξ ∈ dom (apply s (zfNat i)) →
            ∃ N : ℕ, ∀ n ≥ N, TreeIterKeep M hξ (zfNat n) q (apply s (zfNat n)) := by
  classical
  let P := csIterPoset M (iterSpec M) hβ
  let A := ZFSet.sep (fun u ↦ P.Le u p) P.P
  let B := finSeqs (rows M.carrier β)
  have hβM := csIter_mem_M (iterSpec M) hβ
  have hA : A ∈ M.carrier := by
    have h : Definable1 M.carrier (fun u ↦ P.Le u p) :=
      ((P.delta0_le 1 0).spec (M.model.trans P.P_mem hp)).toDefinable
    exact TransitiveModel.sep_mem_of_definable h P.P_mem
  have hB : B ∈ M.carrier := finSeqs_mem_of_mem (rows_mem hβM)
  have hpA : p ∈ A := ZFSet.mem_sep.mpr ⟨hp, .refl hp⟩
  have he : (∅ : ZFSet.{u}) ∈ B := mem_finSeqs.mpr ⟨∅, ZFSet.omega_zero,
    fun _ h ↦ (ZFSet.notMem_empty _ h).elim, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
  have hC : DefinablePred M.carrier (fun ρ ↦ StepR M hβ R (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) ∧
      RowsOK (ρ 1) (ρ 2) (ρ 4)) :=
    (stepR_def M hβ hR).and definable_rowsOK
  have ht : ∀ n ∈ ZFSet.omega, ∀ u ∈ A, ∀ h ∈ B, ∃ q ∈ A, ∃ h' ∈ B,
      StepR M hβ R n u h q h' ∧ RowsOK u h h' := by
    intro n hn u hu h hh
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨hu, hup⟩ := ZFSet.mem_sep.mp hu
    have hspec := (mem_csIterP (iterSpec M) hβ).mp hu
    obtain ⟨h', hh', hrec, hrows⟩ := record_support_rows hβM hspec.2.2.1 hspec.2.2.2.1 hh
    obtain ⟨q, hq, hkeep, hr⟩ := hs i u h h' hup hh hh' hrec
    exact ⟨q, ZFSet.mem_sep.mpr ⟨hq.mem_left, hq.trans hup⟩, h', hh',
      ⟨hq, hr, hrec, fun ξ _ h hξ ↦ hkeep ξ hξ h⟩, hrows⟩
  obtain ⟨s, hsM, hsF, hs0, g, hg0, hstep⟩ := exists_sequence_with_state_init hA hB hpA he
    (R := fun n u h q h' ↦ StepR M hβ R n u h q h' ∧ RowsOK u h h') hC ht
  have hF : ZFSet.IsFunc ZFSet.omega P.P s := by
    refine ⟨fun z hz ↦ ?_, hsF.2⟩
    obtain ⟨i, hi, q, hq, rfl⟩ := ZFSet.mem_prod.mp (hsF.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hi, ZFSet.sep_subset hq⟩
  have hd : ∀ n ∈ ZFSet.omega, P.Le (apply s (insert n n)) (apply s n) := by
    intro n hn
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
    exact (hstep i).1.1
  obtain ⟨q, hqP, hqd, hq, hqk⟩ := treeIterFusion_canon M hβ hsM hF hd
    (eventual M hβ hF g fun i ↦ (hstep i).1.toStep M hβ)
  exact ⟨s, hsM, hF, hs0, g, hg0, hstep, q, hqP, hqd, hq, hqk⟩

/-- After round `i`, every row of the history lies on the support of the condition of round `i`. -/
theorem rows_dom_of_rounds (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {s : ZFSet.{u}}
    (g : ℕ → ZFSet.{u}) (hg0 : g 0 = ∅)
    (hstep : ∀ i : ℕ, StepR M hβ R (zfNat i) (apply s (zfNat i)) (g i)
      (apply s (zfNat (i+1))) (g (i+1)) ∧ RowsOK (apply s (zfNat i)) (g i) (g (i+1))) :
    ∀ i : ℕ, ∀ f ∈ ran (g (i+1)), ∀ x y, ZFSet.pair x y ∈ f →
      x ∈ dom (apply s (zfNat i)) := by
  intro i
  induction i with
  | zero =>
    intro f hf x y hxy
    rcases (hstep 0).2 f hf with h | h
    · rw [hg0] at h
      obtain ⟨a, ha⟩ := mem_ran.mp h
      exact absurd ha (ZFSet.notMem_empty _)
    · exact h x y hxy
  | succ i ih =>
    intro f hf x y hxy
    rcases (hstep (i+1)).2 f hf with h | h
    · exact ((csIterPoset_le_iff (iterSpec M) hβ).mp (hstep i).1.1).2.2.1 (ih f h x y hxy)
    · exact h x y hxy

end E1154.CTM.Iterand
