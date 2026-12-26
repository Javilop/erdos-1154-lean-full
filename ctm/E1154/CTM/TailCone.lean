import E1154.CTM.TailActivate
import E1154.CTM.TailDefinable
import E1154.CTM.IterandSlalom

/-!
# Cones and the generic branches at the coordinates (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3, "Fusion and tables"): the finite ground
tables are read along the generic branches at the protected coordinates. In terms of
`TailRound.lean` (WP2), "the branch at `ξ` passes through the node `t`" is
`∃ r ∈ G, ThroughC hξ r t`. This file shows that this describes one node of each height:

* `coord_le_trees`: below a stronger condition the tree at a coordinate is a subtree (the order
  of the iteration, evaluated);
* `exists_cone`: every condition with `ξ` in its support has an extension that cuts the tree at
  `ξ` into the cone above a ground node of any given height (the cone name is a separation name,
  `SepName.lean`, replaced by an allowed name through `ForcedPosetData.B_full`, as in WP2's
  `exists_activate`);
* `exists_through`: for a generic filter `G` of `P_β` and `q ∈ G` with `ξ ∈ dom q`, at every
  height some node of the tree of `q` at `ξ` is passed through by a member of `G` (density of
  the cones; the dense set is definable from WP2's ground set `ThroughSet`);
* `through_unique`: two nodes of the same height passed through by members of `G` are equal;
* `throughC_genNode`, `throughC_iff_genNode`: for the final generic filter, the node passed
  through is the node of the generic branch of the coordinate (`IterandSlalom.genNode`, with the
  coordinate filter of `IterandCoord.iterSpec_exists_coord`).

Search record (26 Dec 2026): topology-by-example@bc1c08a has no cone lemma for tree iterations
(its `TreeIteration` cones are internal to the fusion of `Sacks`); WP2's `exists_activate`
(`TailActivate.lean`) is the template of `exists_cone`, `IterandSlalom.genNodes_level` the
template of the uniqueness, `FinTree.LocalBasic.eval_order` the template of `coord_le_trees`.
`PureDelta0.toDefinablePred` of topology-by-example (`Internal/HTheta.lean`) is not imported
here; `pureDelta0_definablePred` repeats its four lines.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

attribute [local instance] iterFinTree

/-! ### Bounded predicates -/

open ZFFormula in
/-- A pure bounded predicate is definable over every transitive model. -/
theorem pureDelta0_definablePred {N : Set ZFSet.{u}} [TransitiveModel N]
    {P : (ℕ → ZFSet.{u}) → Prop} (h : PureDelta0 P) : DefinablePred N P := by
  obtain ⟨φ, _, hφ⟩ := h
  refine ⟨φ.reindex (2 * ·), fun _ => ∅, fun _ => TransitiveModel.empty_mem N, fun ρ hρ => ?_⟩
  rw [realize_reindex]
  have hcomp : interleave ρ (fun _ => ∅) ∘ (2 * ·) = ρ := by
    funext i; exact interleave_even ρ (fun _ => ∅) i
  rw [hcomp]
  exact (hφ N TransitiveModel.trans ρ hρ).symm

/-- The code `x` lies in `X` and is comparable with the code `t` (`Pg` is the prefix relation). -/
def CmpIn (x X Pg t : ZFSet.{u}) : Prop :=
  x ∈ X ∧ (ZFSet.pair x t ∈ Pg ∨ ZFSet.pair t x ∈ Pg)

theorem cmpIn_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ CmpIn (ρ 0) (ρ 1) (ρ 2) (ρ 3)) :=
  ((PureDelta0.mem 0 1).and ((PureDelta0.pair_mem 0 3 2).or
    (PureDelta0.pair_mem 3 0 2))).of_iff fun _ ↦ Iff.rfl

/-- On the code of a tree, `CmpIn` describes the cone above a node. -/
theorem cmpIn_st (T : Set (List ℕ)) (t : List ℕ) (x : ZFSet.{u}) :
    (x ∈ ZFSet.omega ∧ CmpIn x (st T) (graph IsPre) (en t)) ↔
      x ∈ (st (CappedNorm.cone T t) : ZFSet.{u}) := by
  unfold CmpIn
  constructor
  · rintro ⟨-, hxT, hc⟩
    obtain ⟨s, hs, rfl⟩ := mem_st.mp hxT
    rw [mem_graph, mem_graph] at hc
    exact en_mem_st.mpr ⟨hs, hc⟩
  · intro hx
    obtain ⟨s, ⟨hs, hc⟩, rfl⟩ := mem_st.mp hx
    exact ⟨en_mem_omega s, en_mem_st.mpr hs, by rw [mem_graph, mem_graph]; exact hc⟩

/-- Some member of `w` of height `l` (that is, `(l, t) ∈ LG` and `(l1, t) ∉ LG`) is the node of
a triple `(r, ξ, t)` of `TS`. -/
def CutD (r ξ TS w LG l l1 : ZFSet.{u}) : Prop :=
  ∃ t ∈ w, (ZFSet.pair l t ∈ LG ∧ ZFSet.pair l1 t ∉ LG) ∧
    ∃ a b, ZFSet.pair a b ∈ TS ∧ a = r ∧ b = ZFSet.pair ξ t

theorem cutD_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    CutD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6)) :=
  (PureDelta0.bex 3 (((PureDelta0.pair_mem 6 0 5).and (PureDelta0.pair_mem 7 0 5).not).and
    (pure_exPair 3 ((PureDelta0.eq 1 3).and (PureDelta0.isPair 4 2 0))))).of_iff
    fun _ ↦ Iff.rfl

theorem cutD_iff {r ξ TS w LG l l1 : ZFSet.{u}} :
    CutD r ξ TS w LG l l1 ↔ ∃ t ∈ w, (ZFSet.pair l t ∈ LG ∧ ZFSet.pair l1 t ∉ LG) ∧
      ZFSet.pair r (ZFSet.pair ξ t) ∈ TS := by
  constructor
  · rintro ⟨t, ht, hl, a, b, hab, rfl, rfl⟩
    exact ⟨t, ht, hl, hab⟩
  · rintro ⟨t, ht, hl, h⟩
    exact ⟨t, ht, hl, _, _, h, rfl, rfl⟩

/-- Height `ℓ` on codes of nodes. -/
theorem height_iff (ℓ : ℕ) (s : List ℕ) :
    (ZFSet.pair (en ℓ) (en s) ∈ (graph LongGe : ZFSet.{u}) ∧
      ZFSet.pair (en (ℓ + 1)) (en s) ∉ (graph LongGe : ZFSet.{u})) ↔ s.length = ℓ := by
  rw [mem_graph, mem_graph]
  simp only [LongGe]
  constructor
  · rintro ⟨h1, h2⟩; omega
  · intro h; exact ⟨by omega, by omega⟩

/-- Comparable nodes of the same height are equal. -/
theorem eq_of_cmp {s t : List ℕ} (h : Cmp (en s : ZFSet.{u}) (en t)) (hl : s.length = t.length) :
    s = t := by
  unfold Cmp at h
  rw [mem_graph, mem_graph] at h
  rcases h with h | h
  · exact List.IsPrefix.eq_of_length h hl
  · exact (List.IsPrefix.eq_of_length h hl.symm).symm

theorem throughC_dom {M : CTM.{u}} {ξ r t : ZFSet.{u}} {hξ : ξ ∈ aleph2In M.carrier}
    (h : ThroughC M hξ r t) : ξ ∈ dom r := by
  unfold ThroughC at h
  exact h.1

theorem throughC_cmp {M : CTM.{u}} {ξ r t : ZFSet.{u}} {hξ : ξ ∈ aleph2In M.carrier}
    (h : ThroughC M hξ r t) {G : Set ZFSet.{u}} (hG : IsGeneric (PreP M hξ) G)
    (hg : restrict r ξ ∈ G) {y : ZFSet.{u}} (hy : y ∈ val G (apply r ξ)) : Cmp y t := by
  unfold ThroughC at h
  exact h.2 G hG hg y hy

/-! ### The order at a coordinate -/

/-- **The order of the iteration at a coordinate.** If `q ≤ p` in `P_β` and `ξ ∈ dom p`, then
in every `P_ξ`-generic extension through `restrict q ξ` the tree of `q` at `ξ` is a subtree of
the tree of `p` at `ξ`. -/
theorem coord_le_trees (M : CTM.{u}) {β q p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (h : (csIterPoset M (iterSpec M) hβ).Le q p) {ξ : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier) (hd : ξ ∈ dom p) {G : Set ZFSet.{u}}
    (hG : IsGeneric (PreP M hξ) G) (hg : restrict q ξ ∈ G) :
    ∃ U T : Set (List ℕ), pNorm.IsCond U ∧ pNorm.IsCond T ∧ val G (apply q ξ) = st U ∧
      val G (apply p ξ) = st T ∧ U ⊆ T := by
  obtain ⟨hq, hp, hs, he⟩ := (csIterPoset_le_iff (iterSpec M) hβ).mp h
  have hpP := (mem_csIterP (iterSpec M) hβ).mp hp
  have hqP := (mem_csIterP (iterSpec M) hβ).mp hq
  have hξβ : ξ ∈ β := hpP.2.2.1 hd
  obtain ⟨hpB, -⟩ := hpP.2.2.2.2 ξ hξβ hd
  obtain ⟨hqB, -⟩ := hqP.2.2.2.2 ξ hξβ (hs hd)
  have hle : ((csIterStageQ M (iterSpec M) hξ).eval hG).Le (val G (apply q ξ))
      (val G (apply p ξ)) := by
    have hval := (truth_mem hG
      (opairName_mem (PreP M hξ).one_mem (M.model.trans (csIterStageQ M (iterSpec M) hξ).B_mem hqB)
        (M.model.trans (csIterStageQ M (iterSpec M) hξ).B_mem hpB))
      (csIterStageQ M (iterSpec M) hξ).Q_le_mem
      (isName_opairName (PreP M hξ).one_mem_P ((csIterStageQ M (iterSpec M) hξ).B_names _ hqB)
        ((csIterStageQ M (iterSpec M) hξ).B_names _ hpB))
      (csIterStageQ M (iterSpec M) hξ).Q_le_name).mpr ⟨_, hg, he ξ hξβ hd⟩
    rw [val_opairName hG.one_mem, ← (csIterStageQ M (iterSpec M) hξ).eval_le hG] at hval
    exact hval
  have hle' := hle
  rw [iterSpec_eval M hξ hG] at hle'
  obtain ⟨U, -, hUc, hUe⟩ := mem_iterPoset_P.mp hle'.mem_left
  obtain ⟨T, -, hTc, hTe⟩ := mem_iterPoset_P.mp hle'.mem_right
  rw [hUe, hTe] at hle'
  exact ⟨U, T, hUc, hTc, hUe, hTe, (iterPoset_le_st.mp hle').2.2.2.2⟩

/-! ### Cones -/

/-- **Cones.** Every condition of `P_β` with `ξ` in its support has an extension that cuts the
tree at `ξ` into the cone above a ground node of height `ℓ`. -/
theorem exists_cone (M : CTM.{u}) {β p : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (iterSpec M) hβ).P) {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hdξ : ξ ∈ dom p) (ℓ : ℕ) :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q p ∧ ∃ s : List ℕ, s.length = ℓ ∧
      ThroughC M hξ q (en s) := by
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
  /- A ground node of height `ℓ` forced into the tree at `ξ`. -/
  obtain ⟨G₀, hG₀, hpG₀⟩ := exists_generic M (PreP M hξ) hpξ
  obtain ⟨T₀, -, hT₀c, hT₀e⟩ := heval G₀ hG₀ hpG₀
  obtain ⟨t, htT₀, htl⟩ := exists_mem_length hT₀c.1 ℓ
  have htM : (en t : ZFSet.{u}) ∈ M.carrier := ht hw (en_mem_omega t)
  have h1 : val G₀ (check (PreP M hξ).one (en t)) ∈ val G₀ (apply p ξ) := by
    rw [val_check hG₀.one_mem, hT₀e]
    exact en_mem_st.mpr htT₀
  obtain ⟨s₀, hsG, hs₀⟩ := (truth_mem hG₀ (hc htM).1 hσM (hc htM).2 hσN).mp h1
  obtain ⟨r, hrG, hrp, hrs⟩ := hG₀.directed hpG₀ hsG
  have hrP : r ∈ (PreP M hξ).P := hG₀.subset hrG
  have hrt : ForcesMem (PreP M hξ) r (check (PreP M hξ).one (en t)) (apply p ξ) :=
    hs₀.mono hrs
  have hNG : ∀ G (hG : IsGeneric (PreP M hξ) G), r ∈ G → ∃ T,
      Real (M.extend (PreP M hξ) hG).carrier T ∧ pNorm.IsCond T ∧ val G (apply p ξ) = st T ∧
        t ∈ T := by
    intro G hG hrG
    have hg : restrict p ξ ∈ G := hG.upward hrG hrp.mem_right hrp
    obtain ⟨T, hTR, hTc, hTe⟩ := heval G hG hg
    have h2 := (forcesMem_iff_forall_generic M (PreP M hξ) hrP (hc htM).1 hσM (hc htM).2
      hσN).mp hrt G hG hrG
    rw [val_check hG.one_mem, hTe] at h2
    exact ⟨T, hTR, hTc, hTe, en_mem_st.mp h2⟩
  /- A name for the cone above `t`. -/
  let νc : ℕ → ZFSet.{u} := fun
    | 0 => apply p ξ
    | 1 => check (PreP M hξ).one (graph IsPre)
    | _ => check (PreP M hξ).one (en t)
  have hνc : ∀ i, νc i ∈ M.carrier ∧ IsName (PreP M hξ).P (νc i) := by
    intro i
    rcases i with _ | _ | i
    · exact ⟨hσM, hσN⟩
    · exact hc (iPar_mem 5)
    · exact hc htM
  obtain ⟨cN, hcM, hcN, hcn⟩ := exists_sepName_omega M (PreP M hξ) cmpIn_pure.{u}
    (fun i ↦ (hνc i).1) (fun i ↦ (hνc i).2)
  have hcv : ∀ G (hG : IsGeneric (PreP M hξ) G) x, x ∈ val G cN ↔ x ∈ ZFSet.omega ∧
      CmpIn x (val G (apply p ξ)) (graph IsPre) (en t) := by
    intro G hG x
    rw [hcn G hG x]
    change (x ∈ ZFSet.omega ∧ CmpIn x (val G (apply p ξ))
      (val G (check (PreP M hξ).one (graph IsPre))) (val G (check (PreP M hξ).one (en t)))) ↔ _
    simp only [val_check hG.one_mem]
  have hcone : ∀ G (hG : IsGeneric (PreP M hξ) G), r ∈ G → ∃ T,
      Real (M.extend (PreP M hξ) hG).carrier T ∧ pNorm.IsCond T ∧ val G (apply p ξ) = st T ∧
        t ∈ T ∧ val G cN = st (CappedNorm.cone T t) := by
    intro G hG hrG
    obtain ⟨T, hTR, hTc, hTe, htT⟩ := hNG G hG hrG
    refine ⟨T, hTR, hTc, hTe, htT, ZFSet.ext fun x ↦ ?_⟩
    rw [hcv G hG x, hTe]
    exact cmpIn_st T t x
  /- The cone name is forced to be a condition below `p(ξ)`; replace it by an allowed name. -/
  have hcQ : ForcesMem (PreP M hξ) r cN (csIterStageQ M (iterSpec M) hξ).qP := by
    refine (forcesMem_iff_forall_generic M (PreP M hξ) hrP hcM
      (csIterStageQ M (iterSpec M) hξ).Q_P_mem hcN
      (csIterStageQ M (iterSpec M) hξ).Q_P_name).mpr fun G hG hrG ↦ ?_
    obtain ⟨T, hTR, hTc, -, htT, hce⟩ := hcone G hG hrG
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
    obtain ⟨T, hTR, hTc, hTe, htT, hce⟩ := hcone G hG hrG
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
      exact hrp
    · rw [hq₁r, hq₁ξ, apply_restrict hpP.2.1 hdξ hξδ]
      exact hτle
  obtain ⟨hqP, hqres, hqp, -⟩ := csIterConcat_props (iterSpec M) hδ hβ hδβ hq₁ hp hq₁le
  have hqF : IsFunction (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) :=
    ((mem_csIterP (iterSpec M) hβ).mp hqP).2.1
  have hdqp : dom p ⊆ dom (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) :=
    ((csIterPoset_le_iff (iterSpec M) hβ).mp hqp).2.2.1
  refine ⟨csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p, hqp, t, htl, ?_⟩
  unfold ThroughC
  refine ⟨hdqp hdξ, fun G hG hg y hy ↦ ?_⟩
  have hres : restrict (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) ξ = r := by
    rw [← restrict_restrict_of_subset hξsub, hqres, hq₁r]
  have hap : apply (csIterConcat (insert (ZFSet.pair ξ τ) r) (insert ξ ξ) p) ξ = τ := by
    rw [← apply_restrict hqF (hdqp hdξ) hξδ, hqres, hq₁ξ]
  rw [hres] at hg
  rw [hap, hτv G hG hg] at hy
  obtain ⟨T, -, -, -, -, hce⟩ := hcone G hG hg
  rw [hce] at hy
  obtain ⟨s', ⟨-, hc'⟩, rfl⟩ := mem_st.mp hy
  unfold Cmp
  rw [mem_graph, mem_graph]
  exact hc'

/-! ### The branch passes through one node of each height -/

/-- In a `P_ξ`-generic extension through `restrict r ξ`, a node passed through by `r` lies in
the tree of every weaker condition `q` with `ξ ∈ dom q`. -/
theorem mem_tree_of_throughC (M : CTM.{u}) {β q r : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hrq : (csIterPoset M (iterSpec M) hβ).Le r q) {ξ : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier) (hd : ξ ∈ dom q) {G : Set ZFSet.{u}}
    (hG : IsGeneric (PreP M hξ) G) (hg : restrict r ξ ∈ G) {s : List ℕ}
    (hth : ThroughC M hξ r (en s)) : en s ∈ val G (apply q ξ) := by
  obtain ⟨U, T, hUc, -, hUe, hTe, hUT⟩ := coord_le_trees M hβ hrq hξ hd hG hg
  obtain ⟨u, huU, hul⟩ := exists_mem_length hUc.1 s.length
  have hc := throughC_cmp hth hG hg (by rw [hUe]; exact en_mem_st.mpr huU)
  rw [eq_of_cmp hc hul] at huU
  rw [hTe]
  exact en_mem_st.mpr (hUT huU)

/-- The restriction of a member of `G` lies in the part of `G` below `ξ`. -/
theorem restrict_mem_part (M : CTM.{u}) {β r : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) hβ) G) (hrG : r ∈ G) {ξ : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier) (hξβ : ξ ⊆ β) :
    restrict r ξ ∈ {p | p ∈ (PreP M hξ).P ∧ p ∈ G} := by
  have hξ' : ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
    ZFSet.mem_insert_of_mem _ hξ
  have hle := csIter_le_restrict_self (iterSpec M) hξ' hβ hξβ (hG.subset hrG)
  exact ⟨(csIter_le_restrict (iterSpec M) hξ' hβ (.refl (hG.subset hrG))).mem_left,
    hG.upward hrG hle.mem_right hle⟩

/-- **The generic branch at `ξ` passes through a node of each height** of the tree of every
`q ∈ G` with `ξ ∈ dom q`. -/
theorem exists_through (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) hβ) G) {q ξ : ZFSet.{u}} (hqG : q ∈ G)
    (hξ : ξ ∈ aleph2In M.carrier) (hdq : ξ ∈ dom q) (ℓ : ℕ) :
    ∃ s : List ℕ, s.length = ℓ ∧
      en s ∈ val {p | p ∈ (PreP M hξ).P ∧ p ∈ G} (apply q ξ) ∧
        ∃ r ∈ G, ThroughC M hξ r (en s) := by
  classical
  have ht := M.model.trans
  have hw : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hqP : q ∈ (csIterPoset M (iterSpec M) hβ).P := hG.subset hqG
  have hξβ : ξ ∈ β := ((mem_csIterP (iterSpec M) hβ).mp hqP).2.2.1 hdq
  have hξsub : ξ ⊆ β := (csIter_isOrdinal (iterSpec M) hβ).isTransitive ξ hξβ
  have hξ' : ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
    ZFSet.mem_insert_of_mem _ hξ
  have hξM : ξ ∈ M.carrier := ht (csIter_mem_M (iterSpec M) hβ) hξβ
  have hTS : ThroughSet M hβ ∈ M.carrier := throughSet_mem M hβ
  have hLG : (graph LongGe : ZFSet.{u}) ∈ M.carrier := iPar_mem 7
  have hl0 : (en ℓ : ZFSet.{u}) ∈ M.carrier := ht hw (en_mem_omega ℓ)
  have hl1 : (en (ℓ + 1) : ZFSet.{u}) ∈ M.carrier := ht hw (en_mem_omega (ℓ + 1))
  have hQ : Definable1 M.carrier (fun r ↦
      CutD r ξ (ThroughSet M hβ) ZFSet.omega (graph LongGe) (en ℓ) (en (ℓ + 1))) := by
    have h := (pureDelta0_definablePred (N := M.carrier) cutD_pure.{u}).reindex
      (fun | 0 => 6 | n + 1 => n)
    have h' := (((((h.spec hξM).spec hTS).spec hw).spec hLG).spec hl0).spec hl1
    exact h'.of_iff fun ρ _ ↦ Iff.rfl
  obtain ⟨r, hrG, hrQ, hrq⟩ := hG.meets_definable_denseBelow hqG hQ fun v hv hvq ↦ by
    have hdv : ξ ∈ dom v := ((csIterPoset_le_iff (iterSpec M) hβ).mp hvq).2.2.1 hdq
    obtain ⟨q', hq'v, s, hsl, hth⟩ := exists_cone M hβ hv hξ hdv ℓ
    refine ⟨q', hq'v.mem_left, hq'v, cutD_iff.mpr ⟨en s, en_mem_omega s, (height_iff ℓ s).mpr hsl,
      (pair_mem_throughSet M hβ).mpr ⟨⟨hq'v.mem_left, hξβ, en_mem_omega s⟩, hξ, hth⟩⟩⟩
  obtain ⟨t, htω, hth, hTSr⟩ := cutD_iff.mp hrQ
  obtain ⟨s, rfl⟩ : ∃ s : List ℕ, en s = t := ⟨de (List ℕ) t, en_de (α := List ℕ) htω⟩
  have hsl := (height_iff ℓ s).mp hth
  obtain ⟨-, hξ₂, hthr⟩ := (pair_mem_throughSet M hβ).mp hTSr
  have hGξ := csIter_generic_restrict (iterSpec M) hξ' hβ hξsub hG
  refine ⟨s, hsl, mem_tree_of_throughC M hβ hrq hξ hdq hGξ
    (restrict_mem_part M hβ hG hrG hξ hξsub) hthr, r, hrG, hthr⟩

/-- **Uniqueness.** Two nodes of the same height passed through by members of a generic filter
are equal. -/
theorem through_unique (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) hβ) G) {ξ r r' : ZFSet.{u}}
    (hξ : ξ ∈ aleph2In M.carrier) (hrG : r ∈ G) (hr'G : r' ∈ G) {s s' : List ℕ}
    (hth : ThroughC M hξ r (en s)) (hth' : ThroughC M hξ r' (en s'))
    (hl : s.length = s'.length) : s = s' := by
  obtain ⟨w, hwG, hwr, hwr'⟩ := hG.directed hrG hr'G
  have hwP := hG.subset hwG
  have hdw : ξ ∈ dom w := ((csIterPoset_le_iff (iterSpec M) hβ).mp hwr).2.2.1 (throughC_dom hth)
  have hξβ : ξ ∈ β := ((mem_csIterP (iterSpec M) hβ).mp hwP).2.2.1 hdw
  have hξsub : ξ ⊆ β := (csIter_isOrdinal (iterSpec M) hβ).isTransitive ξ hξβ
  have hξ' : ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
    ZFSet.mem_insert_of_mem _ hξ
  have hGξ := csIter_generic_restrict (iterSpec M) hξ' hβ hξsub hG
  have hg := restrict_mem_part M hβ hG hwG hξ hξsub
  obtain ⟨U, T, hUc, -, hUe, hTe, hUT⟩ := coord_le_trees M hβ hwr hξ (throughC_dom hth) hGξ hg
  obtain ⟨U', T', -, -, hU'e, hT'e, hUT'⟩ := coord_le_trees M hβ hwr' hξ (throughC_dom hth') hGξ hg
  obtain ⟨u, huU, hul⟩ := exists_mem_length hUc.1 s.length
  have hgr : restrict r ξ ∈ {p | p ∈ (PreP M hξ).P ∧ p ∈ G} :=
    restrict_mem_part M hβ hG hrG hξ hξsub
  have hgr' : restrict r' ξ ∈ {p | p ∈ (PreP M hξ).P ∧ p ∈ G} :=
    restrict_mem_part M hβ hG hr'G hξ hξsub
  have hu1 : en u ∈ val {p | p ∈ (PreP M hξ).P ∧ p ∈ G} (apply r ξ) := by
    rw [hTe]; exact en_mem_st.mpr (hUT huU)
  have huU' : u ∈ U' := by
    have h : (en u : ZFSet.{u}) ∈ st U' := by rw [← hU'e, hUe]; exact en_mem_st.mpr huU
    exact en_mem_st.mp h
  have hu2 : en u ∈ val {p | p ∈ (PreP M hξ).P ∧ p ∈ G} (apply r' ξ) := by
    rw [hT'e]; exact en_mem_st.mpr (hUT' huU')
  have e1 := eq_of_cmp (throughC_cmp hth hGξ hgr hu1) hul
  have e2 := eq_of_cmp (throughC_cmp hth' hGξ hgr' hu2) (hul.trans hl)
  exact e1.symm.trans e2

/-! ### The generic branch of a coordinate -/

variable {M : CTM.{u}} {G : Set ZFSet.{u}}

/-- For the final generic filter, the node passed through at `α` is the node of the generic
branch of the coordinate filter `H` of `IterandCoord.iterSpec_exists_coord`. -/
theorem throughC_genNode
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) {α : ZFSet.{u}}
    (hα : α ∈ aleph2In M.carrier) {H : Set ZFSet.{u}}
    (hH : IsGeneric (iterPoset (M.extend _ (ProperIteration.generic_upTo hG hα)).carrier) H)
    (hsub : ∀ p ∈ G, α ∈ dom p → genNodes (M.extend _ (ProperIteration.generic_upTo hG hα)) H ⊆
      rd (List ℕ) (val (ProperIteration.upTo (S := iterSpec M) α G) (apply p α)))
    {r : ZFSet.{u}} (hrG : r ∈ G) {s : List ℕ} (hth : ThroughC M hα r (en s)) :
    s = genNode (M.extend _ (ProperIteration.generic_upTo hG hα)) H s.length := by
  obtain ⟨hg, hgl⟩ := genNode_spec hH s.length
  have hgr : (en (genNode (M.extend _ (ProperIteration.generic_upTo hG hα)) H s.length) : ZFSet.{u}) ∈
      val (ProperIteration.upTo (S := iterSpec M) α G) (apply r α) := hsub r hrG (throughC_dom hth) hg
  have hsubα : α ⊆ aleph2In M.carrier := isOrdinal_aleph2In.isTransitive _ hα
  have hr : restrict r α ∈ ProperIteration.upTo (S := iterSpec M) α G :=
    restrict_mem_part M (ZFSet.mem_insert _ _) hG hrG hα hsubα
  exact (eq_of_cmp (throughC_cmp hth (ProperIteration.generic_upTo hG hα) hr hgr) hgl).symm

/-- **The branch through the generic node.** If `α` is in the support of some member of the final
generic filter, the nodes passed through at `α` are exactly the nodes of the generic branch. -/
theorem throughC_iff_genNode
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G) {α : ZFSet.{u}}
    (hα : α ∈ aleph2In M.carrier) {H : Set ZFSet.{u}}
    (hH : IsGeneric (iterPoset (M.extend _ (ProperIteration.generic_upTo hG hα)).carrier) H)
    (hsub : ∀ p ∈ G, α ∈ dom p → genNodes (M.extend _ (ProperIteration.generic_upTo hG hα)) H ⊆
      rd (List ℕ) (val (ProperIteration.upTo (S := iterSpec M) α G) (apply p α)))
    {q : ZFSet.{u}} (hqG : q ∈ G) (hdq : α ∈ dom q) (s : List ℕ) :
    (∃ r ∈ G, ThroughC M hα r (en s)) ↔
      s = genNode (M.extend _ (ProperIteration.generic_upTo hG hα)) H s.length := by
  constructor
  · rintro ⟨r, hrG, hth⟩
    exact throughC_genNode hG hα hH hsub hrG hth
  · intro he
    obtain ⟨s', hs'l, -, r, hrG, hth⟩ := exists_through M (ZFSet.mem_insert _ _) hG hqG hα hdq
      s.length
    have h' := throughC_genNode hG hα hH hsub hrG hth
    rw [hs'l, ← he] at h'
    exact ⟨r, hrG, h' ▸ hth⟩

end E1154.CTM.Iterand
