import E1154.CTM.TailRound
import E1154.CTM.SepName

/-!
# Activation of a coordinate (WP2, §5.3 of the paper)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 "Activation", l. 757-767): when the
coordinate `ξ` joins the protected set at round `n`, the condition up to `ξ` forces that the tree
at `ξ` has norms at least `4` (log norms at least `3 B_k / 4`) from some height `b` on. A finite
predense set of conditions deciding such a `b` is read by Lemma `iteration`, keeping the
previously protected coordinates below `ξ` at level `n`, and `L` is the maximum of the finitely
many decided values and the requested lower bound. The tree at `ξ` is then restricted to the cone
above its node of height `L` with the least code. The later tree names are not changed.

* `exists_activate`: the activation step, in terms of `Activated` of `TailRound.lean`.
* `coneOn_st`, `stemNormOn_cone`: the cone above the least node of a given height, on codes.

The new name at `ξ` is a separation name (`E1154/CTM/SepName.lean`) for
`{x ∈ ω | x lies in the cone of p(ξ) above its least node of height L}`, replaced by a name of the
stage's name set through `ForcedPosetData.B_full`.

Search record (26 Dec 2026, rule 1): topology-by-example has no activation or stem restriction
for tree iterations; its sequential names (`TreeIteration`, `Sacks/Localize.lean`) never replace a
tree by a definable subtree uniformly in the generic. `exists_powN` (`TreePoset/Stage.lean`) is the
closest construction and is generalized in `SepName.lean`. The finite reading is
`FinTree.TreeIterLocal.treeIter_keep_predense_finite` (ported, `LocalFinite.lean`).
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

attribute [local instance] iterFinTree

/-! ### The cone above the least node of a given height -/

/-- Every level of a tree is inhabited. -/
theorem exists_mem_length {T : Set (List ℕ)} (hT : pNorm.IsTree T) (L : ℕ) :
    ∃ s ∈ T, s.length = L := by
  induction L with
  | zero => exact ⟨[], hT.nil_mem, rfl⟩
  | succ L ih =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨o, ho⟩ := hT.succ s hs
    exact ⟨s ++ [o], ho, by simp⟩

/-- The node of a given height with the least code. -/
theorem exists_least_node {T : Set (List ℕ)} (hT : pNorm.IsTree T) (L : ℕ) :
    ∃ t ∈ T, t.length = L ∧ ∀ s ∈ T, s.length = L → Coded.enc t ≤ Coded.enc s := by
  classical
  have hex : ∃ k, ∃ s ∈ T, s.length = L ∧ Coded.enc s = k := by
    obtain ⟨s, hs, hl⟩ := exists_mem_length hT L
    exact ⟨_, s, hs, hl, rfl⟩
  obtain ⟨t, ht, hl, hk⟩ := Nat.find_spec hex
  refine ⟨t, ht, hl, fun s hs hsl ↦ ?_⟩
  rw [hk]
  exact Nat.find_min' hex ⟨s, hs, hsl, rfl⟩

/-- The code `x` lies in `X` and is comparable with the member of `X` of height `l` (that is,
`(l, t) ∈ Lg` and `(l1, t) ∉ Lg`) with the least code; `Pg` is the prefix relation. -/
def ConeOn (x X Lg Pg l l1 : ZFSet.{u}) : Prop :=
  x ∈ X ∧ ∃ t ∈ X, (ZFSet.pair l t ∈ Lg ∧ ZFSet.pair l1 t ∉ Lg) ∧
    (∀ t' ∈ t, ¬ (t' ∈ X ∧ ZFSet.pair l t' ∈ Lg ∧ ZFSet.pair l1 t' ∉ Lg)) ∧
    (ZFSet.pair x t ∈ Pg ∨ ZFSet.pair t x ∈ Pg)

open PureDelta0 in
theorem coneOn_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    ConeOn (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) :=
  ((PureDelta0.mem 0 1).and (bex 1 (((pair_mem 5 0 3).and (pair_mem 6 0 3).not).and
    ((ball 0 (((PureDelta0.mem 0 3).and ((pair_mem 6 0 4).and (pair_mem 7 0 4).not)).not)).and
      ((pair_mem 1 0 4).or (pair_mem 0 1 4)))))).of_iff fun _ ↦ Iff.rfl

/-- On the code of a tree, `ConeOn` describes the cone above the node of height `L` with the
least code. -/
theorem coneOn_st {T : Set (List ℕ)} (hT : pNorm.IsTree T) (L : ℕ) :
    ∃ t ∈ T, t.length = L ∧ ∀ x : ZFSet.{u}, (x ∈ ZFSet.omega ∧
      ConeOn x (st T) (graph LongGe) (graph IsPre) (en L) (en (L + 1))) ↔
        x ∈ (st (CappedNorm.cone T t) : ZFSet.{u}) := by
  obtain ⟨t, ht, hl, hmin⟩ := exists_least_node hT L
  have hH : ∀ s : List ℕ, (ZFSet.pair (en L) (en s) ∈ (graph LongGe : ZFSet.{u}) ∧
      ZFSet.pair (en (L + 1)) (en s) ∉ (graph LongGe : ZFSet.{u})) ↔ s.length = L := by
    intro s
    rw [mem_graph, mem_graph]
    simp only [LongGe]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · intro h; exact ⟨by omega, by omega⟩
  refine ⟨t, ht, hl, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨-, hxT, t', ht'T, hH', hm, hc⟩
    obtain ⟨s, hs, rfl⟩ := mem_st.mp hxT
    obtain ⟨t'', ht'', rfl⟩ := mem_st.mp ht'T
    have hl'' := (hH t'').mp hH'
    have he : t'' = t := by
      by_contra hne
      have hlt : Coded.enc t < Coded.enc t'' := by
        refine lt_of_le_of_ne (hmin t'' ht'' hl'') fun h ↦ hne ?_
        exact (en_injective (α := List ℕ) (show en.{u} t = en t'' from congrArg zfNat h)).symm
      exact hm (en t) ((zfNat_mem_zfNat_iff _ _).mpr hlt) ⟨en_mem_st.mpr ht, (hH t).mpr hl⟩
    subst he
    rw [mem_graph, mem_graph] at hc
    exact en_mem_st.mpr ⟨hs, hc⟩
  · intro hx
    obtain ⟨s, ⟨hs, hc⟩, rfl⟩ := mem_st.mp hx
    refine ⟨en_mem_omega s, en_mem_st.mpr hs, en t, en_mem_st.mpr ht, (hH t).mpr hl,
      fun y hy h ↦ ?_, by rw [mem_graph, mem_graph]; exact hc⟩
    obtain ⟨hyT, hyH⟩ := h
    obtain ⟨s', hs', rfl⟩ := mem_st.mp hyT
    have hlt : Coded.enc s' < Coded.enc t :=
      (zfNat_mem_zfNat_iff _ _).mp (show zfNat _ ∈ zfNat _ from hy)
    exact absurd (hmin s' hs' ((hH s').mp hyH)) (not_le.mpr hlt)

/-- The cone above a node of height `L` has one node at each level `≤ L`, and keeps the norms
from height `L` on. -/
theorem stemNormOn_cone {T : Set (List ℕ)} {t : List ℕ} {L : ℕ} (hl : t.length = L)
    (hN : pNorm.NormGe T 4 L) :
    StemNormOn (st (CappedNorm.cone T t) : ZFSet.{u}) (en L) := by
  rw [stemNormOn_st]
  refine ⟨fun s hs s' hs' hsL hs'L hss' ↦ ?_, fun s hs hk ↦ ?_⟩
  · have h1 : s <+: t := hs.2.elim id fun h ↦ (h.eq_of_length (by have := h.length_le; omega)) ▸
      List.prefix_refl _
    have h2 : s' <+: t := hs'.2.elim id fun h ↦ (h.eq_of_length (by have := h.length_le; omega)) ▸
      List.prefix_refl _
    exact (List.prefix_of_prefix_length_le h1 h2 (le_of_eq hss')).eq_of_length hss'
  · have hts : t <+: s := CappedNorm.prefix_of_comparable hs.2 (by omega)
    rw [CappedNorm.norAt_cone hts]
    exact hN s hs.1 hk

/-! ### Activation -/

/-- **Activation** (§5.3). Given `p`, a coordinate `ξ ∈ dom p` outside the finite protected set
`F ⊆ dom p`, and a lower bound `lam`, there are `q ≤ p` keeping level `n` at every coordinate of
`F` and a ground height `L ≥ lam` at which `ξ` is activated in `q`. -/
theorem exists_activate (M : CTM.{u}) {β p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (iterSpec M) hβ).P) {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hdξ : ξ ∈ dom p) (n : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ η ∈ F, η ∈ dom p) (hξF : ξ ∉ F)
    (lam : ℕ) :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q p ∧
      (∀ η (hη : η ∈ aleph2In M.carrier), η ∈ F → TreeIterKeep M hη (zfNat.{u} n) q p) ∧
      ∃ L : ℕ, lam ≤ L ∧ Activated M hξ (zfNat L) q := by
  classical
  have ht := M.model.trans
  have hw : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hpP := (mem_csIterP (iterSpec M) hβ).mp hp
  have hξβ : ξ ∈ β := hpP.2.2.1 hdξ
  have hξ' : ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
    ZFSet.mem_insert_of_mem _ hξ
  have hpξ : restrict p ξ ∈ (PreP M hξ).P :=
    (csIter_le_restrict (iterSpec M) hξ' hβ (.refl hp)).mem_left
  obtain ⟨hpB, hpQ⟩ := hpP.2.2.2.2 ξ hξβ hdξ
  have hσM : apply p ξ ∈ M.carrier := ht (csIterStageQ M (iterSpec M) hξ).B_mem hpB
  have hσN : IsName (PreP M hξ).P (apply p ξ) := (csIterStageQ M (iterSpec M) hξ).B_names _ hpB
  have hone : (PreP M hξ).one ∈ M.carrier := (PreP M hξ).one_mem
  have hc {x : ZFSet.{u}} (hx : x ∈ M.carrier) :
      check (PreP M hξ).one x ∈ M.carrier ∧ IsName (PreP M hξ).P (check (PreP M hξ).one x) :=
    ⟨check_mem hone hx, isName_check (PreP M hξ).one_mem_P x⟩
  -- the tree at `ξ` in a generic extension through `restrict p ξ`
  have heval : ∀ G (hG : IsGeneric (PreP M hξ) G), restrict p ξ ∈ G →
      ∃ T, Real (M.extend (PreP M hξ) hG).carrier T ∧ pNorm.IsCond T ∧
        val G (apply p ξ) = st T := by
    intro G hG hg
    have h := (truth_mem hG hσM (csIterStageQ M (iterSpec M) hξ).Q_P_mem hσN
      (csIterStageQ M (iterSpec M) hξ).Q_P_name).mpr ⟨_, hg, hpQ⟩
    rw [← (csIterStageQ M (iterSpec M) hξ).eval_P hG, iterSpec_eval M hξ hG] at h
    exact mem_iterPoset_P.mp h
  /- A name for the set of heights from which on the tree at `ξ` has norms at least `4`. -/
  let νb : ℕ → ZFSet.{u} := fun
    | 0 => apply p ξ
    | 1 => check (PreP M hξ).one ZFSet.omega
    | 2 => check (PreP M hξ).one (graph LongGe)
    | 3 => check (PreP M hξ).one (graph IsFst)
    | 4 => check (PreP M hξ).one (graph NorGe)
    | 5 => check (PreP M hξ).one (graph IsKid)
    | _ => check (PreP M hξ).one (en (4 : ℕ))
  have hνb : ∀ i, νb i ∈ M.carrier ∧ IsName (PreP M hξ).P (νb i) := by
    intro i
    rcases i with _ | _ | _ | _ | _ | _ | i
    · exact ⟨hσM, hσN⟩
    · exact hc hw
    · exact hc (iPar_mem 7)
    · exact hc (iPar_mem 8)
    · exact hc (iPar_mem 11)
    · exact hc (iPar_mem 12)
    · exact hc (ht hw (en_mem_omega _))
  obtain ⟨bN, hbM, hbN, hb⟩ := exists_sepName_omega M (PreP M hξ)
    (normGeOn_pure.{u} 2 3 4 5 6 1 7 0) (fun i ↦ (hνb i).1) (fun i ↦ (hνb i).2)
  have hbv : ∀ G (hG : IsGeneric (PreP M hξ) G) (m : ℕ), zfNat m ∈ val G bN ↔
      NormGeOn ZFSet.omega (graph LongGe) (graph IsFst) (graph NorGe) (graph IsKid)
        (val G (apply p ξ)) (en (4 : ℕ)) (zfNat m) := by
    intro G hG m
    rw [hb G hG]
    change (zfNat m ∈ ZFSet.omega ∧ NormGeOn (val G (check (PreP M hξ).one ZFSet.omega))
      (val G (check (PreP M hξ).one (graph LongGe))) (val G (check (PreP M hξ).one (graph IsFst)))
      (val G (check (PreP M hξ).one (graph NorGe))) (val G (check (PreP M hξ).one (graph IsKid)))
      (val G (apply p ξ)) (val G (check (PreP M hξ).one (en (4 : ℕ)))) (zfNat m)) ↔ _
    simp only [val_check hG.one_mem]
    exact and_iff_right (zfNat_mem_omega m)
  /- The conditions deciding such a height. -/
  let D := ZFSet.sep (fun s ↦ ∃ m ∈ ZFSet.omega, ForcesMem (PreP M hξ) s
    (check (PreP M hξ).one m) bN) (PreP M hξ).P
  have hDM : D ∈ M.carrier := by
    have hchk := (definable2_check hone).reindex (fun | 0 => 1 | _ => 0)
    have hfm := ((definable3_forcesMem (PreP M hξ)).reindex
      (fun | 0 => 3 | 1 => 1 | _ => 0)).spec hbM
    have h : Definable1 M.carrier (fun s ↦ ∃ m ∈ ZFSet.omega, ForcesMem (PreP M hξ) s
        (check (PreP M hξ).one m) bN) :=
      (DefinablePred.bex_const ht hw (DefinablePred.ex (hchk.and hfm))).of_iff fun ρ _ ↦ by
        constructor
        · rintro ⟨m, hm, c, -, hcm, h⟩
          have hcm' : c = check (PreP M hξ).one m := hcm
          subst hcm'
          exact ⟨m, hm, h⟩
        · rintro ⟨m, hm, h⟩
          exact ⟨m, hm, check (PreP M hξ).one m, check_mem hone (ht hw hm), rfl, h⟩
    exact sep_mem_of_definable h (PreP M hξ).P_mem
  have hdD : IsPredenseBelow (PreP M hξ) D (restrict p ξ) := by
    intro v hv
    obtain ⟨G, hG, hvG⟩ := exists_generic M (PreP M hξ) hv.mem_left
    have hg : restrict p ξ ∈ G := hG.upward hvG hv.mem_right hv
    obtain ⟨T, -, hTc, hTe⟩ := heval G hG hg
    obtain ⟨b, hbT⟩ := hTc.2 4
    have h1 : zfNat b ∈ val G bN :=
      (hbv G hG b).mpr (by rw [hTe]; exact (normGeOn_st T 4 b).mpr hbT)
    have hbmem : zfNat.{u} b ∈ M.carrier := ht hw (zfNat_mem_omega b)
    rw [← val_check hG.one_mem (zfNat b)] at h1
    obtain ⟨s, hsG, hs⟩ := (truth_mem hG (hc hbmem).1 hbM (hc hbmem).2 hbN).mp h1
    obtain ⟨w, hwG, hwv, hws⟩ := hG.directed hvG hsG
    have hwP : w ∈ (PreP M hξ).P := hG.subset hwG
    exact ⟨w, ZFSet.mem_sep.mpr ⟨hwP, zfNat b, zfNat_mem_omega b, hs.mono hws⟩,
      w, hwP, hwv, ForcingPoset.Le.refl hwP⟩
  /- Lemma `iteration` below `ξ`, keeping the protected coordinates below `ξ`. -/
  have hF' : ∀ η ∈ F.filter (· ∈ ξ), η ∈ dom (restrict p ξ) := fun η h ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    rw [dom_restrict]
    exact ZFSet.mem_inter.mpr ⟨hF η h1, h2⟩
  obtain ⟨r, hr, hrk, g, hg, hgp⟩ :=
    FinTree.TreeIterLocal.treeIter_keep_predense_finite M hξ' hpξ n (F.filter (· ∈ ξ)) hF' hDM hdD
  have hrP : r ∈ (PreP M hξ).P := hr.mem_left
  have hgM : g ∈ M.carrier := ht (finSeqs_mem_of_mem hDM) hg
  have hranM : ran g ∈ M.carrier := ran_mem hgM
  have hm : ∀ x ∈ ran g, ∃ m : ℕ,
      ForcesMem (PreP M hξ) x (check (PreP M hξ).one (zfNat m)) bN := by
    intro x hx
    obtain ⟨-, m, hm, h⟩ := ZFSet.mem_sep.mp (FinTree.TreeIterLocal.mem_of_mem_ran_finSeqs hg hx)
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hm
    exact ⟨k, h⟩
  choose! mf hmf using hm
  obtain ⟨B, hB⟩ := ((FinTree.TreeIterLocal.finite_ran_finSeqs hg).image mf).bddAbove
  set L := max lam B with hLdef
  have hmL : ∀ x ∈ ran g, mf x ≤ L := fun x hx ↦
    le_trans (hB (Set.mem_image_of_mem mf (show x ∈ (ran g).toSet from hx))) (le_max_right _ _)
  /- Below `r` the tree at `ξ` has norms at least `4` from height `L` on. -/
  have hNG : ∀ G (hG : IsGeneric (PreP M hξ) G), r ∈ G → ∃ T,
      Real (M.extend (PreP M hξ) hG).carrier T ∧ pNorm.IsCond T ∧ val G (apply p ξ) = st T ∧
        pNorm.NormGe T 4 L := by
    intro G hG hrG
    have hg : restrict p ξ ∈ G := hG.upward hrG hr.mem_right hr
    obtain ⟨T, hTR, hTc, hTe⟩ := heval G hG hg
    have hQ : Definable1 M.carrier (fun v ↦ ∃ x ∈ ran g, (PreP M hξ).Le v x) :=
      (Delta0Pred.bex_const ht hranM ((PreP M hξ).delta0_le 1 0)).toDefinable
    obtain ⟨v, hvG, ⟨x, hx, hvx⟩, -⟩ := hG.meets_definable_denseBelow hrG hQ fun v _ hvr ↦ by
      obtain ⟨x, hx, w, hw, hwv, hwx⟩ := hgp v hvr
      exact ⟨w, hw, hwv, x, hx, hwx⟩
    have hxG : x ∈ G := hG.upward hvG hvx.mem_right hvx
    have hbmem : zfNat.{u} (mf x) ∈ M.carrier := ht hw (zfNat_mem_omega _)
    have h1 := (forcesMem_iff_forall_generic M (PreP M hξ) hvx.mem_right (hc hbmem).1 hbM
      (hc hbmem).2 hbN).mp (hmf x hx) G hG hxG
    rw [val_check hG.one_mem, hbv G hG, hTe] at h1
    have h2 := (normGeOn_st T 4 (mf x)).mp h1
    exact ⟨T, hTR, hTc, hTe, fun s hs hk ↦ h2 s hs (le_trans (hmL x hx) hk)⟩
  /- A name for the cone above the least node of height `L`. -/
  let νc : ℕ → ZFSet.{u} := fun
    | 0 => apply p ξ
    | 1 => check (PreP M hξ).one (graph LongGe)
    | 2 => check (PreP M hξ).one (graph IsPre)
    | 3 => check (PreP M hξ).one (en L)
    | _ => check (PreP M hξ).one (en (L + 1))
  have hνc : ∀ i, νc i ∈ M.carrier ∧ IsName (PreP M hξ).P (νc i) := by
    intro i
    rcases i with _ | _ | _ | _ | i
    · exact ⟨hσM, hσN⟩
    · exact hc (iPar_mem 7)
    · exact hc (iPar_mem 5)
    · exact hc (ht hw (en_mem_omega L))
    · exact hc (ht hw (en_mem_omega (L + 1)))
  obtain ⟨cN, hcM, hcN, hcn⟩ := exists_sepName_omega M (PreP M hξ) coneOn_pure.{u}
    (fun i ↦ (hνc i).1) (fun i ↦ (hνc i).2)
  have hcv : ∀ G (hG : IsGeneric (PreP M hξ) G) x, x ∈ val G cN ↔ x ∈ ZFSet.omega ∧
      ConeOn x (val G (apply p ξ)) (graph LongGe) (graph IsPre) (en L) (en (L + 1)) := by
    intro G hG x
    rw [hcn G hG x]
    change (x ∈ ZFSet.omega ∧ ConeOn x (val G (apply p ξ))
      (val G (check (PreP M hξ).one (graph LongGe))) (val G (check (PreP M hξ).one (graph IsPre)))
      (val G (check (PreP M hξ).one (en L))) (val G (check (PreP M hξ).one (en (L + 1))))) ↔ _
    simp only [val_check hG.one_mem]
  have hcone : ∀ G (hG : IsGeneric (PreP M hξ) G), r ∈ G → ∃ T t,
      Real (M.extend (PreP M hξ) hG).carrier T ∧ pNorm.IsCond T ∧ val G (apply p ξ) = st T ∧
        pNorm.NormGe T 4 L ∧ t ∈ T ∧ t.length = L ∧ val G cN = st (CappedNorm.cone T t) := by
    intro G hG hrG
    obtain ⟨T, hTR, hTc, hTe, hTN⟩ := hNG G hG hrG
    obtain ⟨t, htT, htl, hiff⟩ := coneOn_st.{u} hTc.1 L
    refine ⟨T, t, hTR, hTc, hTe, hTN, htT, htl, ZFSet.ext fun x ↦ ?_⟩
    rw [hcv G hG x, hTe]
    exact hiff x
  /- The cone name is forced to be a condition below `p(ξ)`; replace it by an allowed name. -/
  have hcQ : ForcesMem (PreP M hξ) r cN (csIterStageQ M (iterSpec M) hξ).qP := by
    refine (forcesMem_iff_forall_generic M (PreP M hξ) hrP hcM
      (csIterStageQ M (iterSpec M) hξ).Q_P_mem hcN
      (csIterStageQ M (iterSpec M) hξ).Q_P_name).mpr fun G hG hrG ↦ ?_
    obtain ⟨T, t, hTR, hTc, -, -, htT, -, hce⟩ := hcone G hG hrG
    rw [hce, ← (csIterStageQ M (iterSpec M) hξ).eval_P hG, iterSpec_eval M hξ hG]
    exact mem_iterPoset_P.mpr ⟨_, real_cone hTR t, hTc.cone htT, rfl⟩
  obtain ⟨τ, hτB, hτeq⟩ := (csIterStageQ M (iterSpec M) hξ).B_full r hrP cN hcM hcN hcQ
  have hτM : τ ∈ M.carrier := ht (csIterStageQ M (iterSpec M) hξ).B_mem hτB
  have hτN : IsName (PreP M hξ).P τ := (csIterStageQ M (iterSpec M) hξ).B_names _ hτB
  have hτv : ∀ G (hG : IsGeneric (PreP M hξ) G), r ∈ G → val G τ = val G cN :=
    fun G hG hrG ↦ (forcesEq_iff_forall_generic M (PreP M hξ) hrP hτM hcM hτN hcN).mp hτeq
      G hG hrG
  have hτQ : ForcesMem (PreP M hξ) r τ (csIterStageQ M (iterSpec M) hξ).qP := by
    refine (forcesMem_iff_forall_generic M (PreP M hξ) hrP hτM
      (csIterStageQ M (iterSpec M) hξ).Q_P_mem hτN
      (csIterStageQ M (iterSpec M) hξ).Q_P_name).mpr fun G hG hrG ↦ ?_
    rw [hτv G hG hrG]
    exact (forcesMem_iff_forall_generic M (PreP M hξ) hrP hcM
      (csIterStageQ M (iterSpec M) hξ).Q_P_mem hcN
      (csIterStageQ M (iterSpec M) hξ).Q_P_name).mp hcQ G hG hrG
  have hτle : ForcesMem (PreP M hξ) r (opairName (PreP M hξ).one τ (apply p ξ))
      (csIterStageQ M (iterSpec M) hξ).qLe := by
    refine (forcesMem_iff_forall_generic M (PreP M hξ) hrP (opairName_mem hone hτM hσM)
      (csIterStageQ M (iterSpec M) hξ).Q_le_mem (isName_opairName (PreP M hξ).one_mem_P hτN hσN)
      (csIterStageQ M (iterSpec M) hξ).Q_le_name).mpr fun G hG hrG ↦ ?_
    obtain ⟨T, t, hTR, hTc, hTe, -, htT, -, hce⟩ := hcone G hG hrG
    rw [val_opairName hG.one_mem, hτv G hG hrG, hce, hTe,
      ← (csIterStageQ M (iterSpec M) hξ).eval_le hG, iterSpec_eval M hξ hG]
    exact iterPoset_le_st.mpr ⟨real_cone hTR t, hTR, hTc.cone htT, hTc, CappedNorm.cone_subset⟩
  /- The successor condition `r ⌢ τ`, then the old tail of `p`. -/
  have hδ : insert ξ ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
    FinTree.TreeIterLocal.succ_mem M hξ
  have hξδ : ξ ∈ insert ξ ξ := ZFSet.mem_insert _ _
  have hξsub : ξ ⊆ insert ξ ξ := fun _ h ↦ ZFSet.mem_insert_of_mem _ h
  have hδβ : insert ξ ξ ⊆ β := by
    intro η hη
    rcases ZFSet.mem_insert_iff.mp hη with rfl | h
    · exact hξβ
    exact (csIter_isOrdinal (iterSpec M) hβ).isTransitive _ hξβ h
  obtain ⟨hq₁, hq₁r, hq₁ξ⟩ := csIter_succ_insert (iterSpec M) hξ hδ
    (mem_twoStepP.mpr ⟨hrP, hτB, hτQ⟩)
  have hq₁F : IsFunction (insert (ZFSet.pair ξ τ) r) :=
    ((mem_csIterP (iterSpec M) hδ).mp hq₁).2.1
  have hpδ : restrict p (insert ξ ξ) ∈ (csIterPoset M (iterSpec M) hδ).P :=
    (csIter_le_restrict (iterSpec M) hδ hβ (.refl hp)).mem_left
  have hdq₁ : ξ ∈ dom (insert (ZFSet.pair ξ τ) r) := mem_dom.mpr ⟨_, ZFSet.mem_insert _ _⟩
  have hq₁le : (csIterPoset M (iterSpec M) hδ).Le (insert (ZFSet.pair ξ τ) r)
      (restrict p (insert ξ ξ)) := by
    refine FinTree.TreeIterLocal.order_of_last (hξ := hξ) hq₁ hpδ hdq₁ ?_ ?_
    · rw [hq₁r, restrict_restrict_of_subset hξsub]
      exact hr
    · rw [hq₁r, hq₁ξ, apply_restrict hpP.2.1 hdξ hξδ]
      exact hτle
  obtain ⟨hqP, hqres, hqp, -⟩ := csIterConcat_props (iterSpec M) hδ hβ hδβ hq₁ hp hq₁le
  have hqF : IsFunction (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) :=
    ((mem_csIterP (iterSpec M) hβ).mp hqP).2.1
  have hdqp : dom p ⊆ dom (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) :=
    ((csIterPoset_le_iff (iterSpec M) hβ).mp hqp).2.2.1
  refine ⟨csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p, hqp, fun η hη hηF ↦ ?_,
    L, le_max_left _ _, ?_⟩
  · -- keep at the protected coordinates
    have hdη := hF η hηF
    have hηβ : η ∈ β := hpP.2.2.1 hdη
    by_cases hηξ : η ∈ ξ
    · have hk := hrk η hη (Finset.mem_filter.mpr ⟨hηF, hηξ⟩)
      have hηsub : η ⊆ ξ := (csIter_isOrdinal (iterSpec M) hξ').isTransitive _ hηξ
      have hηδ : η ∈ insert ξ ξ := ZFSet.mem_insert_of_mem _ hηξ
      have hηsubδ : η ⊆ insert ξ ξ := fun _ h ↦ ZFSet.mem_insert_of_mem _ (hηsub h)
      have hdr : η ∈ dom r := ((csIterPoset_le_iff (iterSpec M) hξ').mp hr).2.2.1
        (by rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hdη, hηξ⟩)
      have hdq₁η : η ∈ dom (insert (ZFSet.pair ξ τ) r) := by
        have h : η ∈ dom (restrict (insert (ZFSet.pair ξ τ) r) ξ) := by rw [hq₁r]; exact hdr
        rw [dom_restrict] at h
        exact (ZFSet.mem_inter.mp h).1
      have hres : restrict (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) η =
          restrict r η :=
        calc restrict (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) η
            = restrict (restrict (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p)
                (insert ξ ξ)) η := (restrict_restrict_of_subset hηsubδ).symm
          _ = restrict (restrict (insert (ZFSet.pair ξ τ) r) ξ) η := by
              rw [hqres, restrict_restrict_of_subset hηsub]
          _ = restrict r η := by rw [hq₁r]
      have hap : apply (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) η =
          apply r η := by
        rw [← apply_restrict hqF (hdqp hdη) hηδ, hqres]
        calc apply (insert (ZFSet.pair ξ τ) r) η
            = apply (restrict (insert (ZFSet.pair ξ τ) r) ξ) η :=
              (apply_restrict hq₁F hdq₁η hηξ).symm
          _ = apply r η := by rw [hq₁r]
      intro G hG hg
      rw [hres] at hg
      have h := hk G hG hg
      rw [hap, ← apply_restrict hpP.2.1 hdη hηξ]
      exact h
    · have hηne : η ≠ ξ := fun h ↦ hξF (h ▸ hηF)
      have hηδ : η ∉ insert ξ ξ := fun h ↦ (ZFSet.mem_insert_iff.mp h).elim hηne hηξ
      have hap : apply (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) η =
          apply p η := CSIter.concat_apply hpP.2.1 hqF hdη hηδ
      have hη' : η ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
        ZFSet.mem_insert_of_mem _ hη
      obtain ⟨hpηB, hpηQ⟩ := hpP.2.2.2.2 η hηβ hdη
      intro G hG hg
      have hle := csIter_le_restrict (iterSpec M) hη' hβ hqp
      have hgp : restrict p η ∈ G := hG.upward hg hle.mem_right hle
      rw [hap]
      apply FinTreeIteration.refl
      have h := (truth_mem hG (ht (csIterStageQ M (iterSpec M) hη).B_mem hpηB)
        (csIterStageQ M (iterSpec M) hη).Q_P_mem
        ((csIterStageQ M (iterSpec M) hη).B_names _ hpηB)
        (csIterStageQ M (iterSpec M) hη).Q_P_name).mpr ⟨_, hgp, hpηQ⟩
      rw [← (csIterStageQ M (iterSpec M) hη).eval_P hG, iterSpec_eval M hη hG] at h
      exact h
  · -- the coordinate `ξ` is activated at height `L`
    unfold Activated
    refine ⟨zfNat_mem_omega L, hdqp hdξ, fun G hG hg ↦ ?_⟩
    have hres : restrict (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) ξ = r := by
      rw [← restrict_restrict_of_subset hξsub, hqres, hq₁r]
    have hap : apply (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) ξ = τ := by
      rw [← apply_restrict hqF (hdqp hdξ) hξδ, hqres, hq₁ξ]
    rw [hres] at hg
    obtain ⟨T, t, -, -, -, hTN, -, htl, hce⟩ := hcone G hG hg
    rw [hap, hτv G hG hg, hce]
    exact stemNormOn_cone htl hTN

end E1154.CTM.Iterand
