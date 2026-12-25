/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver

Modified 2026 for Javilop/erdos-1154-lean-full (WP2): the finite localization
`sacksIter_keep_predense_finite` of DRMacIver/topology-by-example@bc1c08a
`Forcing/Sacks/Localize.lean`, ported from Sacks forcing to any `FinTreeIteration`. The size
bound `sacksWidth n ^ F.card` and the fixed-length tuples become finite sequences
(`finSeqs D`), and `sacks_narrow_successor` becomes `narrowFin_successor_fin`.
-/
module

public import E1154.CTM.FinTree.LocalBranches
public import TopologyByExample.Forcing.Sacks.Tree
public import TopologyByExample.Forcing.PartitionForcing.Width

/-!
# Finite localization for tree iterations with finite narrowing

`treeIter_keep_predense_finite`: below any condition `p` of the countable support iteration,
a predense set `D ∈ M` can be narrowed to a finite subset, given as the range of a finite
sequence in `finSeqs D`, while level `n` is kept on a finite set `F ⊆ dom p` of coordinates.
This is Lemma `iteration` of the paper (paper l. 693, a name is read by a finite table on the
coordinates of `F`) in the form of a predense set of deciding conditions.

Reuse search (25 Dec 2026): topology-by-example has the statement only for Sacks forcing
(`Sacks/Localize.lean`, with a colour bound); its proof is ported here unchanged except for
the bound. `zfFinSeq` (Sacks/Tree) and `PartitionForcing.finite_mem` are imported.
Mathlib: `Set.Finite.fin_embedding`, `Set.Finite.biUnion`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace TopologyByExample.Forcing.FinTree.TreeIterLocal

open TopologyByExample.Forcing.TreeIterFusion TransitiveModel

/-! ### Finite sequences -/

theorem mem_ran_zfFinSeq {k : ℕ} {f : Fin k → ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ ran (zfFinSeq k f) ↔ ∃ j : Fin k, x = f j := by
  rw [mem_ran]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := mem_zfFinSeq_iff.mp hi
    exact ⟨j, (ZFSet.pair_inj.mp hj).2⟩
  · rintro ⟨j, rfl⟩
    exact ⟨zfNat.{u} j.val, mem_zfFinSeq_iff.mpr ⟨j, rfl⟩⟩

theorem zfFinSeq_mem_finSeqs {D : ZFSet.{u}} {k : ℕ} {f : Fin k → ZFSet.{u}}
    (hf : ∀ j, f j ∈ D) : zfFinSeq k f ∈ finSeqs D := by
  refine mem_finSeqs.mpr ⟨zfNat.{u} k, zfNat_mem_omega k, fun pr hpr => ?_, fun x hx => ?_⟩
  · obtain ⟨j, rfl⟩ := mem_zfFinSeq_iff.mp hpr
    exact ZFSet.pair_mem_prod.mpr ⟨zfNat_mem_iff.mpr j.isLt, hf j⟩
  · obtain ⟨j, hj, rfl⟩ := mem_zfNat_nat_iff.mp hx
    refine ⟨f ⟨j, hj⟩, mem_zfFinSeq_iff.mpr ⟨⟨j, hj⟩, rfl⟩, fun y hy => ?_⟩
    obtain ⟨j', hj'⟩ := mem_zfFinSeq_iff.mp hy
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hj'
    have hFin : (⟨j, hj⟩ : Fin k) = j' := Fin.ext (zfNat_injective h1)
    exact hFin ▸ h2

theorem mem_of_mem_ran_finSeqs {D g x : ZFSet.{u}} (hg : g ∈ finSeqs D) (hx : x ∈ ran g) :
    x ∈ D := by
  obtain ⟨m, -, hF⟩ := mem_finSeqs.mp hg
  obtain ⟨i, hix⟩ := mem_ran.mp hx
  exact (ZFSet.pair_mem_prod.mp (hF.1 hix)).2

theorem finite_ran_finSeqs {D g : ZFSet.{u}} (hg : g ∈ finSeqs D) : (ran g).toSet.Finite := by
  obtain ⟨m, hm, hF⟩ := mem_finSeqs.mp hg
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hm
  refine (Set.finite_range fun j : Fin k => apply g (zfNat.{u} j.val)).subset fun x hx => ?_
  obtain ⟨i, hix⟩ := mem_ran.mp ((ZFSet.mem_toSet _ _).mp hx)
  obtain ⟨j, hj, rfl⟩ := mem_zfNat_nat_iff.mp (ZFSet.pair_mem_prod.mp (hF.1 hix)).1
  exact ⟨⟨j, hj⟩, apply_eq_of_mem (isFunction_of_isFunc hF) hix⟩

/-- A finite subset of `D` is the range of a finite sequence in `D`. -/
theorem exists_finSeq_ran {D H : ZFSet.{u}} (hfin : H.toSet.Finite) (hsub : H ⊆ D) :
    ∃ g ∈ finSeqs D, ∀ x, x ∈ ran g ↔ x ∈ H := by
  obtain ⟨k, f, hf⟩ := hfin.fin_embedding
  have hmem (x : ZFSet.{u}) : x ∈ Set.range f ↔ x ∈ H := by
    rw [hf]; exact ZFSet.mem_toSet _ _
  refine ⟨zfFinSeq k f, zfFinSeq_mem_finSeqs fun j => hsub ((hmem _).mp ⟨j, rfl⟩),
    fun x => ?_⟩
  rw [mem_ran_zfFinSeq]
  constructor
  · rintro ⟨j, rfl⟩
    exact (hmem _).mp ⟨j, rfl⟩
  · intro hx
    obtain ⟨j, rfl⟩ := (hmem x).mpr hx
    exact ⟨j, rfl⟩

variable [FinTreeIteration.{u}]

/-! ### Finite narrowing at a successor stage -/

section Successor

variable {M : CTM.{u}} {ξ : ZFSet.{u}} {hξ : ξ ∈ aleph2In M.carrier} {p A : ZFSet.{u}}

/-- Narrow an antichain at a successor stage to a finite predense subfamily. The values at `ξ`
of the compatible members lie in a finite set of the extension, and distinct members of the
antichain have distinct values there. -/
theorem narrowFin_successor_fin (hp : p ∈ (succPoset M hξ).P) (hdp : ξ ∈ dom p)
    (hA : A ∈ M.carrier) (ha : (succPoset M hξ).IsAntichain A)
    (hd : ∀ a ∈ A, ξ ∈ dom a) (hpred : IsPredenseBelow (succPoset M hξ) A p) (n : ℕ) :
    ∃ r, (succPoset M hξ).Le r p ∧ TreeIterKeep M hξ (zfNat n) r p ∧
      ∃ C ∈ M.carrier, IsCountableIn M.carrier C ∧ C ⊆ A ∧ C.toSet.Finite ∧
        IsPredenseBelow (succPoset M hξ) C r := by
  have hr0 := (csIter_le_restrict (FinTreeIteration.spec M) (ZFSet.mem_insert_of_mem _ hξ)
    (succ_mem M hξ) (.refl hp)).mem_left
  obtain ⟨G, hG, hgp⟩ := exists_generic M (prev M hξ) hr0
  obtain ⟨S, hS, B, -, hfin, C, hC, hc, hca, hf⟩ := narrowFin_fibre hG hp hdp hgp hA ha hd n
  let K : Set ZFSet.{u} := {a | a ∈ C ∧ restrict a ξ ∈ G ∧ val G (apply a ξ) ∈ B}
  have hinj : Set.InjOn (fun a => val G (apply a ξ)) K := by
    intro a ⟨haC, hag, -⟩ b ⟨hbC, hbg, -⟩ hab
    by_contra hne
    have hx := eval_last hG (ha.1 (hca haC)) (hd a (hca haC)) hag
    refine ha.2 a (hca haC) b (hca hbC) hne (lift_compat hG (ha.1 (hca haC)) (hd a (hca haC))
      hag (ha.1 (hca hbC)) (hd b (hca hbC)) hbg ?_)
    have hab' : val G (apply a ξ) = val G (apply b ξ) := hab
    rw [← hab']
    exact ⟨_, hx, .refl hx, .refl hx⟩
  have hK : K.Finite := Set.Finite.of_finite_image (hfin.finite.subset (by
    rintro _ ⟨a, ⟨-, -, hb⟩, rfl⟩
    exact (ZFSet.mem_toSet _ _).mpr hb)) hinj
  obtain ⟨C', hC'M, hC'⟩ := PartitionForcing.finite_mem hK fun a ha => M.model.trans hC ha.1
  have hC'C : C' ⊆ C := fun a h => ((hC' a).mp h).1
  obtain ⟨r, hr, hrk, hrc⟩ := pullback hG hp hdp hgp hA hd hpred hC'M hS
    fun a haA hg hcomp => (hC' a).mpr ⟨(hf a haA hg hcomp).1, hg, (hf a haA hg hcomp).2⟩
  exact ⟨r, hr, hrk, C', hC'M, isCountableIn_of_subset hC'M hC hC'C hc,
    fun a h => hca (hC'C h), hK.subset fun a h => (hC' a).mp ((ZFSet.mem_toSet _ _).mp h), hrc⟩

end Successor

/-! ### Finite localization along the iteration -/

/-- Definability of `∃ g ∈ finSeqs D, IsPredenseBelow P (ran g) q`. -/
private theorem definable_exists_finSeqPredense (M : CTM.{u}) {β D : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hD : D ∈ M.carrier) :
    Definable1 M.carrier (fun q => ∃ g ∈ finSeqs D,
      IsPredenseBelow (csIterPoset M (FinTreeIteration.spec M) hβ) (ran g) q) := by
  let P := csIterPoset M (FinTreeIteration.spec M) hβ
  have hw : ZFSet.omega.{u} ∈ M.carrier := omega_mem
  have hFuns := finSeqs_mem_of_mem hD
  have hPred : DefinablePred M.carrier (fun ρ =>
      ∀ r ∈ P.P, P.Le r (ρ 1) →
        ∃ x ∈ P.P, (∃ i ∈ ZFSet.omega.{u}, ZFSet.pair i x ∈ ρ 0) ∧ P.Compat r x) :=
    DefinablePred.ball_const M.model.trans P.P_mem
      ((P.delta0_le 0 2).toDefinable.imp
        (DefinablePred.bex_const M.model.trans P.P_mem
          ((DefinablePred.bex_const M.model.trans hw
            (PureDelta0.pair_mem 0 1 3).toDefinablePred).and
            (P.delta0_compat 1 0).toDefinable)))
  refine (DefinablePred.bex_const M.model.trans hFuns hPred).of_iff fun ρ _ => ?_
  simp only [envCons_zero, envCons_succ]
  refine exists_congr fun g => and_congr_right fun hg => ?_
  obtain ⟨m, hm, hgF⟩ := mem_finSeqs.mp hg
  constructor
  · intro h r hr
    obtain ⟨x, _, ⟨i, _, hix⟩, hcomp⟩ := h r hr.mem_left hr
    exact ⟨x, mem_ran.mpr ⟨i, hix⟩, hcomp⟩
  · intro h r _ hr
    obtain ⟨x, hx, hcomp⟩ := h r hr
    obtain ⟨i, hix⟩ := mem_ran.mp hx
    have hi : i ∈ m := (ZFSet.pair_mem_prod.mp (hgF.1 hix)).1
    exact ⟨x, hcomp.choose_spec.2.2.mem_right,
      ⟨i, isOrdinal_omega.isTransitive.mem_trans hi hm, hix⟩, hcomp⟩

/-- Finite localization (Lemma `iteration`): a predense set `D ∈ M` below `p` has a finite
subset, the range of a finite sequence in `D`, predense below some `q ≤ p` that keeps level `n`
on the finite set `F ⊆ dom p`. -/
theorem treeIter_keep_predense_finite (M : CTM.{u}) {β p D : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (FinTreeIteration.spec M) hβ).P)
    (n : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ ξ ∈ F, ξ ∈ dom p)
    (hD : D ∈ M.carrier) (hd : IsPredenseBelow (csIterPoset M (FinTreeIteration.spec M) hβ) D p) :
    ∃ q, (csIterPoset M (FinTreeIteration.spec M) hβ).Le q p ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F → TreeIterKeep M hξ (zfNat.{u} n) q p) ∧
      ∃ g ∈ finSeqs D,
        IsPredenseBelow (csIterPoset M (FinTreeIteration.spec M) hβ) (ran g) q := by
  classical
  let S := FinTreeIteration.spec M
  let P := csIterPoset M S hβ
  induction F using Finset.strongInductionOn generalizing p with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨a, ha, q, -, hqp, hqa⟩ := hd p (.refl hp)
      exact ⟨q, hqp, by simp, zfFinSeq 1 (fun _ => a), zfFinSeq_mem_finSeqs fun _ => ha,
        fun v hv => ⟨a, mem_ran_zfFinSeq.mpr ⟨0, rfl⟩, .of_le (hv.trans hqa)⟩⟩
    let X : Set Ordinal.{u} := {r | ∃ ξ ∈ F, ξ.rank = r}
    have hx : X.Nonempty := by
      obtain ⟨ξ, hξ⟩ := hne
      exact ⟨ξ.rank, ξ, hξ, rfl⟩
    obtain ⟨ξ, hξF, hmin⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) X hx
    have hdξ := hF _ hξF
    have hξβ := ((mem_csIterP S hβ).mp hp).2.2.1 hdξ
    have hξ := csIter_subset_kappa S hβ hξβ
    let δ := insert ξ ξ
    have hδ := succ_mem M hξ
    have hδβ : δ ⊆ β := by
      intro η hη
      rcases ZFSet.mem_insert_iff.mp hη with rfl | h
      · exact hξβ
      exact (csIter_isOrdinal S hβ).isTransitive _ hξβ h
    let E := F.erase ξ
    have hE : ∀ η ∈ E, η ∈ dom p ∧ η ∉ δ := by
      intro η hη
      obtain ⟨hne, h⟩ := Finset.mem_erase.mp hη
      refine ⟨hF η h, fun h' => ?_⟩
      rcases ZFSet.mem_insert_iff.mp h' with he | he
      · exact hne he
      exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) X
        ⟨η, h, rfl⟩ (hmin ▸ ZFSet.rank_lt_of_mem he)
    let R := succPoset M hξ
    let A0 := ZFSet.sep (fun a => ∃ v ∈ P.P, a = restrict v δ ∧ Protected M hβ n E p v ∧
        ∃ g ∈ finSeqs D, IsPredenseBelow P (ran g) v) R.P
    have hA0_mem : A0 ∈ M.carrier := by
      have hRestr := (Delta0Pred.isRestrict M.model.trans TransitiveModel.nonempty 2 0 1).spec
        (csIter_mem_M S hδ)
      have hBody : Definable2 M.carrier (fun a v => a = restrict v δ ∧ Protected M hβ n E p v ∧
          ∃ g ∈ finSeqs D, IsPredenseBelow P (ran g) v) :=
        hRestr.toDefinable.and (((definable_protected hp n E (fun η h => (hE η h).1)).and
          (definable_exists_finSeqPredense M hβ hD)).reindex (fun _ => 1))
      have hEx := DefinablePred.bex_const M.model.trans P.P_mem
        (hBody.reindex (fun | 0 => 1 | _ => 0))
      exact sep_mem_of_definable (hEx.of_iff fun _ _ => Iff.rfl) R.P_mem
    have hA0_dense : R.IsDenseBelow (restrict p δ) A0 := by
      intro r hr hrp
      obtain ⟨hu, hur, hup, -⟩ := csIterConcat_props S hδ hβ hδβ hr hp hrp
      have hdom := ((csIterPoset_le_iff S hβ).mp hup).2.2.1
      obtain ⟨v, hv, hk, g, hg, hgPred⟩ := ih E (Finset.erase_ssubset hξF) hu
        (fun η h => hdom (hE η h).1) (fun z hz => hd z (hz.trans hup))
      have hle := csIter_le_restrict S hδ hβ hv
      rw [hur] at hle
      have hk' : Protected M hβ n E p v := by
        refine ⟨hv.trans hup, fun η hη hηE G hG hg => ?_⟩
        have h := hk η hη hηE G hG hg
        rw [concat_apply ((mem_csIterP S hβ).mp hp).2.1 ((mem_csIterP S hβ).mp hu).2.1
          (hE η hηE).1 (hE η hηE).2] at h
        exact h
      exact ⟨_, ZFSet.mem_sep.mpr ⟨hle.mem_left, v, hv.mem_left, rfl, hk', g, hg, hgPred⟩, hle⟩
    have hpR := (csIter_le_restrict S hδ hβ (.refl hp)).mem_left
    have hξδ : ξ ∈ δ := ZFSet.mem_insert _ _
    have hdR : ξ ∈ dom (restrict p δ) := by
      rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hdξ, hξδ⟩
    obtain ⟨A, hA, hAA0, hmax⟩ := exists_max_antichain_in_subset R hA0_mem ZFSet.sep_subset
    obtain ⟨hAM, ha⟩ := (mem_antichainsIn R).mp hA
    have hpredA : IsPredenseBelow R A (restrict p δ) := by
      intro a h
      obtain ⟨b, hb, hba⟩ := hA0_dense a h.mem_left h
      obtain ⟨c, hc, w, hw, hwb, hwc⟩ := hmax b hb
      exact ⟨c, hc, w, hw, hwb.trans hba, hwc⟩
    have hda : ∀ a ∈ A, ξ ∈ dom a := fun a haA => by
      obtain ⟨_, v, -, rfl, hv, -⟩ := ZFSet.mem_sep.mp (hAA0 haA)
      exact ((csIterPoset_le_iff S hδ).mp (csIter_le_restrict S hδ hβ hv.1)).2.2.1 hdR
    obtain ⟨r, hr, hrk, C, hCM, hCctbl, hCA, hCfin, hCr⟩ :=
      narrowFin_successor_fin hpR hdR hAM ha hda hpredA n
    have hPickG : ∀ a ∈ C, ∃ v ∈ P.P, a = restrict v δ ∧ Protected M hβ n E p v ∧
        ∃ g ∈ finSeqs D, IsPredenseBelow P (ran g) v := fun a haC =>
      (ZFSet.mem_sep.mp (hAA0 (hCA haC))).2
    choose! vF hvF haEq hvProt gF hgF hgPred using hPickG
    let K : Set ZFSet.{u} := ⋃ a ∈ C.toSet, (ran (gF a)).toSet
    have hKfin : K.Finite :=
      hCfin.biUnion fun a ha => finite_ran_finSeqs (hgF a ((ZFSet.mem_toSet _ _).mp ha))
    have hKD : ∀ x ∈ K, x ∈ D := fun x hx => by
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
      exact mem_of_mem_ran_finSeqs (hgF a ((ZFSet.mem_toSet _ _).mp ha))
        ((ZFSet.mem_toSet _ _).mp hxa)
    obtain ⟨H, hHM, hH⟩ := PartitionForcing.finite_mem hKfin fun x hx => M.model.trans hD (hKD x hx)
    have hAntiC : R.IsAntichain C := ⟨fun _ h => ha.1 (hCA h),
      fun a h b h' => ha.2 a (hCA h) b (hCA h')⟩
    have hCsubBr : C ⊆ branches M hβ hδ n E p H := by
      intro a haC
      unfold branches
      refine ZFSet.mem_sep.mpr
        ⟨ha.1 (hCA haC), vF a, hvF a haC, haEq a haC, hvProt a haC, fun w hw => ?_⟩
      obtain ⟨b, hbRan, hwb⟩ := hgPred a haC w hw
      exact ⟨b, (hH b).mpr (Set.mem_iUnion₂.mpr ⟨a, (ZFSet.mem_toSet _ _).mpr haC,
        (ZFSet.mem_toSet _ _).mpr hbRan⟩), hwb⟩
    obtain ⟨q, hq, hres, hpr⟩ := mix_branches hδβ hp hr n E hE hHM hCM hCctbl hAntiC hCr hCsubBr
    have hkeepξ : TreeIterKeep M hξ (zfNat.{u} n) q p := by
      have hdq := ((csIterPoset_le_iff S hβ).mp hq.1).2.2.1 hdξ
      rw [← hres] at hrk
      have hξs : ξ ⊆ δ := fun _ h => ZFSet.mem_insert_of_mem _ h
      unfold TreeIterKeep at hrk
      rw [restrict_restrict_of_subset hξs,
        apply_restrict ((mem_csIterP S hβ).mp hq.1.mem_left).2.1 hdq hξδ,
        apply_restrict ((mem_csIterP S hβ).mp hp).2.1 hdξ hξδ] at hrk
      exact hrk
    obtain ⟨g, hg, hgH⟩ := exists_finSeq_ran (D := D) (H := H)
      (hKfin.subset fun x hx => (hH x).mp ((ZFSet.mem_toSet _ _).mp hx))
      (fun x hx => hKD x ((hH x).mp hx))
    refine ⟨q, hq.1, fun η hη hmem => ?_, g, hg, fun v hv => ?_⟩
    · by_cases he : η = ξ
      · subst η; exact hkeepξ
      exact hq.2 η hη (Finset.mem_erase.mpr ⟨he, hmem⟩)
    obtain ⟨a, haH, hcomp⟩ := hpr v hv
    exact ⟨a, (hgH a).mpr haH, hcomp⟩

end TopologyByExample.Forcing.FinTree.TreeIterLocal
