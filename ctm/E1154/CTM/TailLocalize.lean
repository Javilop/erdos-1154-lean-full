import E1154.CTM.TailDefinable
import E1154.CTM.IterandFront

/-!
# Table localization (WP2, Lemma `iteration` with tables, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.2 Lemma `iteration`, l. 690-735, and §5.1
Lemma `one`, l. 646-678): below any condition and for a finite protected set `F`, a name with
values in a ground set is read by a finite ground table on prefixes of the branches at `F`, by a
strengthening that keeps level `n` at `F`.

The induction runs on the least protected coordinate `ξ` (as topology-by-example's
`Sacks/Localize.lean`, ported as `FinTree.LocalFinite`), with tables carried along:

* `exists_forces_pure`: a bounded statement about names true in one generic extension is forced
  by a condition of the generic;
* `exists_cone_front`: Lemma `one` for a dense open set of `iterPoset N`, in cone form: every cone
  at a fixed height of the strengthened tree lies in the set;
* `throughC_mono`, `throughC_restrict`: the branch notion `ThroughC` is stable;

Search record (26 Dec 2026): topology-by-example@bc1c08a reads names along tree iterations by
finite predense sets only (`Sacks/Localize`, `TreeIteration/Localize`); no table form, and no
cone form of a front lemma, in it or in Mathlib. Reused: `CappedNorm.exists_front`,
`IsCond.cone`, `real_cone`, `real_biUnion` (WP2), `truth_lemma`, `PureDelta0.exists_formula`,
`csIter_le_restrict`, `FinTree.TreeIterLocal.eval_order`.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller
  ProperIteration

attribute [local instance] iterFinTree

/-! ### Forcing a bounded statement from one generic -/

/-- A bounded statement about names of `M`, true in one generic extension, is forced by a
condition of that generic. -/
theorem exists_forces_pure {M : CTM.{u}} (P : ForcingPoset M.carrier)
    {Φ : (ℕ → ZFSet.{u}) → Prop} (hΦ : PureDelta0 Φ) {ρ : ℕ → ZFSet.{u}}
    (hρM : ∀ i, ρ i ∈ M.carrier) (hρN : ∀ i, IsName P.P (ρ i))
    {G : Set ZFSet.{u}} (hG : IsGeneric P G) (h : Φ (val G ∘ ρ)) :
    ∃ s ∈ G, ∀ H, IsGeneric P H → s ∈ H → Φ (val H ∘ ρ) := by
  obtain ⟨φ, -, hφ⟩ := hΦ.exists_formula
  have hreal (H : Set ZFSet.{u}) (hH : IsGeneric P H) :
      Realize (M.extend P hH).carrier φ (val H ∘ ρ) ↔ Φ (val H ∘ ρ) :=
    hφ _ (M.extend P hH).model.trans _ fun i ↦ ⟨ρ i, hρM i, hρN i, rfl⟩
  obtain ⟨s, hs, hf⟩ := (truth_lemma hG φ hρM hρN).mp ((hreal G hG).mpr h)
  exact ⟨s, hs, fun H hH hsH ↦ (hreal H hH).mp ((truth_lemma hH φ hρM hρN).mpr ⟨s, hsH, hf⟩)⟩

/-! ### Lemma `one` in cone form -/

section ConeFront

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- Two prefixes of one list are comparable. -/
theorem prefix_comparable {s w t : List ℕ} (hs : s <+: t) (hw : w <+: t) :
    s <+: w ∨ w <+: s := by
  rcases le_total s.length w.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le hs hw h)
  · exact Or.inr (List.prefix_of_prefix_length_le hw hs h)

/-- Cutting a cone at a shorter prefix of its stem changes nothing. -/
theorem cone_cone_of_prefix {T : Set (List ℕ)} {w t : List ℕ} (hwt : w <+: t) :
    CappedNorm.cone (CappedNorm.cone T t) w = CappedNorm.cone T t := by
  ext s
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h.2 with h' | h'
  · exact prefix_comparable h' hwt
  · exact Or.inr (hwt.trans h')

/-- **Lemma `one`, cone form.** For a dense open set `E ∈ N` of conditions of `iterPoset N`,
below every condition `p` and for every `n` there are `q ≤ₙ p` and a height `ℓ` such that the
cone of `q` at every node of height `ℓ` lies in `E`. -/
theorem exists_cone_front {E : ZFSet.{u}} (hE : E ∈ N) (hdense : (iterPoset N).IsDense E)
    (hopen : ∀ y ∈ E, ∀ x, (iterPoset N).Le x y → x ∈ E) (hEP : E ⊆ iterP N)
    {p : ZFSet.{u}} (hp : p ∈ iterP N) (n : ℕ) :
    ∃ q : Set (List ℕ), Real N q ∧ pNorm.IsCond q ∧ pNorm.LeN n q (rd (List ℕ) p) ∧
      ∃ ℓ : ℕ, ∀ t ∈ q, t.length = ℓ → (st (CappedNorm.cone q t) : ZFSet.{u}) ∈ E := by
  classical
  obtain ⟨hpR, hpc, -⟩ := rd_of_mem_iterP hp
  have hEω : ∀ y ∈ E, y ⊆ ZFSet.omega := fun y hy ↦ by
    obtain ⟨T, -, -, rfl⟩ := mem_iterP.mp (hEP hy)
    exact st_subset T
  have hFH : CappedNorm.FrontHyp pNorm {T | Real N T} (ASet E) (rd (List ℕ) p) n := by
    refine ⟨fun T hT w ↦ real_cone hT w, fun t ↦ real_unmarkedIn hE hEω hpR n t,
      fun T hT hTc ↦ ?_, fun U hU V hV hVc hVU ↦ ?_⟩
    · have hTP : (st T : ZFSet.{u}) ∈ (iterPoset N).P := mem_iterPoset_P.mpr ⟨T, hT, hTc, rfl⟩
      obtain ⟨y, hyE, hyT⟩ := hdense _ hTP
      obtain ⟨U, -, -, rfl⟩ := mem_iterP.mp (hEP hyE)
      obtain ⟨hU, -, hUc, -, hUT⟩ := iterPoset_le_st.mp hyT
      exact ⟨U, hU, hUc, hUT, hyE⟩
    · have hU' : (st U : ZFSet.{u}) ∈ E := hU
      obtain ⟨hUR, hUc⟩ := of_st_mem_iterP (hEP hU')
      exact hopen _ hU' _ (iterPoset_le_st.mpr ⟨hV, hUR, hVc, hUc, hVU⟩)
  obtain ⟨F, V, hV, hqc, hqle, hfront⟩ := CappedNorm.exists_front hFH hpc
  have hVR : ∀ w ∈ F, Real N (V w) := fun w hw ↦ (hV w hw).1
  have hqR : Real N (⋃ w ∈ F, V w) := real_biUnion F hVR
  refine ⟨⋃ w ∈ F, V w, hqR, hqc, hqle, F.sup List.length, fun t ht hl ↦ ?_⟩
  have hcc : pNorm.IsCond (CappedNorm.cone (⋃ w ∈ F, V w) t) := hqc.cone ht
  obtain ⟨w, hw, hwc, hsub⟩ := hfront _ hcc CappedNorm.cone_subset
  have hlw : w.length ≤ t.length := by rw [hl]; exact Finset.le_sup (f := List.length) hw
  have hwt : w <+: t := by
    rcases hwc.2 with h | h
    · exact h
    · have he : t = w := h.eq_of_length (le_antisymm h.length_le hlw)
      rw [he]
  rw [cone_cone_of_prefix hwt] at hsub
  obtain ⟨-, hVE, hVc, -⟩ := hV w hw
  have hVE' : (st (V w) : ZFSet.{u}) ∈ E := hVE
  exact hopen _ hVE' _ (iterPoset_le_st.mpr ⟨real_cone hqR t, hVR w hw, hcc, hVc, hsub⟩)

end ConeFront

/-! ### The branch notion -/

section Through

variable {M : CTM.{u}}

/-- `ThroughC` depends only on the restriction through `ξ + 1`. -/
theorem throughC_restrict {ξ δ r t : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (hr : IsFunction r)
    (hξδ : ξ ∈ δ) (hδ : ξ ⊆ δ) :
    ThroughC M hξ (restrict r δ) t ↔ ThroughC M hξ r t := by
  unfold ThroughC
  rw [dom_restrict, ZFSet.mem_inter, restrict_restrict_of_subset hδ]
  constructor
  · rintro ⟨⟨hd, -⟩, h⟩
    refine ⟨hd, fun G hG hg ↦ ?_⟩
    rw [← apply_restrict hr hd hξδ]
    exact h G hG hg
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, hξδ⟩, fun G hG hg ↦ ?_⟩
    rw [apply_restrict hr hd hξδ]
    exact h G hG hg

/-- `ThroughC` passes to stronger conditions. -/
theorem throughC_mono {γ ξ w r t : ZFSet.{u}}
    (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hξ : ξ ∈ aleph2In M.carrier)
    (h : (csIterPoset M (iterSpec M) hγ).Le w r) (hr : ThroughC M hξ r t) :
    ThroughC M hξ w t := by
  obtain ⟨hd, hth⟩ := hr
  have hw := (mem_csIterP (iterSpec M) hγ).mp h.mem_left
  have hrP := (mem_csIterP (iterSpec M) hγ).mp h.mem_right
  have hdw : ξ ∈ dom w := ((csIterPoset_le_iff (iterSpec M) hγ).mp h).2.2.1 hd
  refine ⟨hdw, fun G hG hg y hy ↦ hth G hG ?_ y ?_⟩
  · have hres := csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hγ h
    exact hG.upward hg hres.mem_right hres
  · have : TransitiveModel (M.extend _ hG).carrier := (M.extend _ hG).model
    have hδ := FinTree.TreeIterLocal.succ_mem M hξ
    have hle := csIter_le_restrict (iterSpec M) hδ hγ h
    have hξδ : ξ ∈ insert ξ ξ := ZFSet.mem_insert _ _
    have hξs : ξ ⊆ insert ξ ξ := fun _ h ↦ ZFSet.mem_insert_of_mem _ h
    have hdr : ξ ∈ dom (restrict r (insert ξ ξ)) := by
      rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hd, hξδ⟩
    have hg' : restrict (restrict w (insert ξ ξ)) ξ ∈ G := by
      rw [restrict_restrict_of_subset hξs]; exact hg
    have ho := FinTree.TreeIterLocal.eval_order (hξ := hξ) hG hle hdr hg'
    rw [apply_restrict hw.2.1 hdw hξδ, apply_restrict hrP.2.1 hd hξδ,
      FinTreeIteration.eval M hξ hG] at ho
    obtain ⟨U, -, -, hU⟩ := mem_iterPoset_P.mp ho.mem_left
    obtain ⟨T, -, -, hT⟩ := mem_iterPoset_P.mp ho.mem_right
    have ho' := ho
    rw [hU, hT] at ho'
    obtain ⟨-, -, -, -, hUT⟩ := iterPoset_le_st.mp ho'
    rw [hU] at hy
    rw [hT]
    exact st_subset_st_iff.mpr hUT hy

end Through

/-! ### Codes of heights -/

section Heights

/-- On codes: height at most `L`. -/
theorem heightLe_en (r : List ℕ) (L : ℕ) :
    (∀ j ∈ (ZFSet.omega : ZFSet.{u}), (en L : ZFSet.{u}) ∈ j →
      ZFSet.pair j (en r : ZFSet.{u}) ∉ (graph LongGe : ZFSet.{u})) ↔ r.length ≤ L := by
  rw [forall_omega (α := ℕ)]
  simp only [mem_graph, LongGe]
  refine ⟨fun h ↦ ?_, fun h j hj hl ↦ ?_⟩
  · by_contra hlt
    exact h (L + 1) ((zfNat_mem_zfNat_iff L (L + 1)).mpr (Nat.lt_succ_self L))
      (show L + 1 ≤ r.length by omega)
  · have hLj : L < j := (zfNat_mem_zfNat_iff L j).mp hj
    have hjr : j ≤ r.length := hl
    omega

/-- Every node of height `ℓ` of the code `x` belongs to `K` (`LG = graph LongGe`, `w = ω`). -/
def CovD (x ℓ LG w K : ZFSet.{u}) : Prop :=
  ∀ y ∈ x, ZFSet.pair ℓ y ∈ LG → (∀ j ∈ w, ℓ ∈ j → ZFSet.pair j y ∉ LG) → y ∈ K

theorem covD_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ CovD (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) :=
  (PureDelta0.ball 0 ((PureDelta0.pair_mem 2 0 3).imp
    ((PureDelta0.ball 4 ((PureDelta0.mem 3 0).imp (PureDelta0.pair_mem 0 1 4).not)).imp
      (PureDelta0.mem 0 5)))).of_iff fun _ ↦ Iff.rfl

theorem covD_st (T : Set (List ℕ)) (ℓ : ℕ) (K : ZFSet.{u}) :
    CovD (st T : ZFSet.{u}) (en ℓ) (graph LongGe) ZFSet.omega K ↔
      ∀ s ∈ T, s.length = ℓ → (en s : ZFSet.{u}) ∈ K := by
  unfold CovD
  rw [ball_st_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [heightLe_en, mem_graph]
  exact ⟨fun h hl ↦ h (show LongGe ℓ s from hl.ge) hl.le,
    fun h h1 h2 ↦ h (le_antisymm h2 h1)⟩

/-- On codes: every node of `T` is comparable with `t`. -/
theorem cmpAllD_st (T : Set (List ℕ)) (t : List ℕ) :
    CmpAllD (st T : ZFSet.{u}) (en t) (graph IsPre) ↔ T ⊆ CappedNorm.cone T t := by
  unfold CmpAllD
  rw [ball_st_iff]
  simp only [mem_graph, IsPre]
  exact ⟨fun h s hs ↦ ⟨hs, h s hs⟩, fun h s hs ↦ (h hs).2⟩

end Heights

/-! ### The cone reading at a successor stage -/

section Successor

variable {M : CTM.{u}} {ξ : ZFSet.{u}} {hξ : ξ ∈ aleph2In M.carrier}

variable (M) in
/-- The successor segment `P_{ξ+1}`. -/
noncomputable abbrev SucP {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) : ForcingPoset M.carrier :=
  csIterPoset M (iterSpec M) (FinTree.TreeIterLocal.succ_mem M hξ)

/-- **Cone reading at `ξ`.** Below `p ∈ P_{ξ+1}`, for an antichain `A` predense below `p`, there
are `r ≤ p` keeping level `n` at `ξ` and a finite ground table `k` from node codes to `A` such
that the branch at `ξ` passes through an entry of `k`, and below `r` a passage through `t ∈ dom k`
is compatible only with `k t` in `A`. -/
theorem cone_successor {p A : ZFSet.{u}} (hp : p ∈ (SucP M hξ).P) (hdp : ξ ∈ dom p)
    (hA : A ∈ M.carrier) (ha : (SucP M hξ).IsAntichain A)
    (hd : ∀ a ∈ A, ξ ∈ dom a) (hpred : IsPredenseBelow (SucP M hξ) A p) (n : ℕ) :
    ∃ r, (SucP M hξ).Le r p ∧ TreeIterKeep M hξ (zfNat n) r p ∧
      ∃ k ∈ M.carrier, IsFunction k ∧ (dom k).toSet.Finite ∧
        (∀ t ∈ dom k, t ∈ (st pNorm.Full : ZFSet.{u}) ∧ apply k t ∈ A) ∧
        (∀ w, (SucP M hξ).Le w r →
          ∃ w', (SucP M hξ).Le w' w ∧ ∃ t ∈ dom k, ThroughC M hξ w' t) ∧
        (∀ t ∈ dom k, ∀ w, (SucP M hξ).Le w r → ThroughC M hξ w t →
          ∀ a ∈ A, (SucP M hξ).Compat w a → a = apply k t) := by
  classical
  have : TransitiveModel M.carrier := M.model
  have ht := M.model.trans
  have hδ := FinTree.TreeIterLocal.succ_mem M hξ
  have hξ' : ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) := ZFSet.mem_insert_of_mem _ hξ
  have hξδ : ξ ∈ insert ξ ξ := ZFSet.mem_insert _ _
  have hξs : ξ ⊆ insert ξ ξ := fun _ h ↦ ZFSet.mem_insert_of_mem _ h
  have hpξ := (csIter_le_restrict (iterSpec M) hξ' hδ (.refl hp)).mem_left
  obtain ⟨G, hG, hgp⟩ := exists_generic M (PreP M hξ) hpξ
  have : TransitiveModel (M.extend _ hG).carrier := (M.extend _ hG).model
  have hT := FinTree.TreeIterLocal.eval_last (hξ := hξ) hG hp hdp hgp
  have hanti := FinTree.TreeIterLocal.fibre_antichain (hξ := hξ) hG ha hd
  have hfp := FinTree.TreeIterLocal.fibre_predense (hξ := hξ) hG hp hdp hgp hA ha.1 hd hpred
  have hBN := FinTree.TreeIterLocal.fibre_mem (hξ := hξ) hG hA ha.1 hd
  rw [FinTreeIteration.eval M hξ hG] at hT hanti hfp
  set N := (M.extend _ hG).carrier with hNdef
  set T := val G (apply p ξ) with hTdef
  set B := FinTree.TreeIterLocal.fibre (hξ := hξ) hG A with hBdef
  have hTN : T ∈ N := (M.extend _ hG).model.trans (iterPoset N).P_mem hT
  have hle : (iterPoset N).le ∈ N := (iterPoset N).le_mem
  have hPN : (iterPoset N).P ∈ N := (iterPoset N).P_mem
  have hBN' : B ∈ N := hBN
  -- the dense open set of cones below a member of the fibre, or incompatible with `T`
  set E : ZFSet.{u} := ZFSet.sep (fun x ↦ (∃ b ∈ B, ZFSet.pair x b ∈ (iterPoset N).le) ∨
    ¬ ∃ r' ∈ (iterPoset N).P, ZFSet.pair r' x ∈ (iterPoset N).le ∧
      ZFSet.pair r' T ∈ (iterPoset N).le) (iterPoset N).P with hEdef
  have hEN : E ∈ N := sep_mem_of_definable (by zfdef) hPN
  have hEd : (iterPoset N).IsDense E := by
    intro x hx
    by_cases hc : (iterPoset N).Compat x T
    · obtain ⟨y, hy, hyx, hyT⟩ := hc
      obtain ⟨b, hb, z, hz, hzy, hzb⟩ := hfp y hyT
      exact ⟨z, ZFSet.mem_sep.mpr ⟨hz, .inl ⟨b, hb, hzb⟩⟩, hzy.trans hyx⟩
    · exact ⟨x, ZFSet.mem_sep.mpr ⟨hx, .inr fun ⟨r', hr', h1, h2⟩ ↦ hc ⟨r', hr', h1, h2⟩⟩,
        .refl hx⟩
  have hEo : ∀ y ∈ E, ∀ x, (iterPoset N).Le x y → x ∈ E := by
    intro y hy x hxy
    rcases (ZFSet.mem_sep.mp hy).2 with ⟨b, hb, hyb⟩ | hinc
    · exact ZFSet.mem_sep.mpr ⟨hxy.mem_left,
        .inl ⟨b, hb, hxy.trans (show (iterPoset N).Le y b from hyb)⟩⟩
    · refine ZFSet.mem_sep.mpr ⟨hxy.mem_left, .inr fun ⟨r', hr', h1, h2⟩ ↦ hinc ?_⟩
      have h1' : (iterPoset N).Le r' x := h1
      exact ⟨r', hr', h1'.trans hxy, h2⟩
  obtain ⟨S, hSR, hSc, hSle, ℓ, hcone⟩ :=
    exists_cone_front hEN hEd hEo ZFSet.sep_subset hT n
  obtain ⟨hTR, hTc, hTe⟩ := rd_of_mem_iterP hT
  have hSP : (st S : ZFSet.{u}) ∈ iterP N := mem_iterP.mpr ⟨S, hSR, hSc, rfl⟩
  -- the table at height `ℓ`
  have hpick : ∀ t ∈ S, t.length = ℓ → ∃ a ∈ A, restrict a ξ ∈ G ∧
      (iterPoset N).Le (st (CappedNorm.cone S t)) (val G (apply a ξ)) := by
    intro t htS htl
    have hcE := hcone t htS htl
    have hcc : pNorm.IsCond (CappedNorm.cone S t) := hSc.cone htS
    have hcR : Real N (CappedNorm.cone S t) := real_cone hSR t
    have hcT : (iterPoset N).Le (st (CappedNorm.cone S t)) T := by
      rw [hTe]
      exact iterPoset_le_st.mpr ⟨hcR, hTR, hcc, hTc, CappedNorm.cone_subset.trans hSle.subset⟩
    rcases (ZFSet.mem_sep.mp hcE).2 with ⟨b, hb, hcb⟩ | hinc
    · obtain ⟨a, haA, hag, rfl⟩ := (FinTree.TreeIterLocal.mem_fibre (hξ := hξ) hG ha.1 hd).mp hb
      exact ⟨a, haA, hag, hcb⟩
    · exact (hinc ⟨_, hcT.mem_left, ForcingPoset.Le.refl hcT.mem_left, hcT⟩).elim
  choose! aOf haOf using hpick
  set Lv : Finset (List ℕ) := (pNorm.level ℓ).filter (· ∈ S) with hLv
  have hmemLv {t : List ℕ} : t ∈ Lv ↔ t ∈ S ∧ t.length = ℓ := by
    rw [hLv, Finset.mem_filter, CappedNorm.mem_level]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hSc.1.full h.1, h.2⟩, h.1⟩⟩
  set K : Set ZFSet.{u} := (fun t ↦ ZFSet.pair (en t) (aOf t)) '' (Lv : Set (List ℕ)) with hKdef
  have hKfin : K.Finite := (Lv.finite_toSet).image _
  have hKM : K ⊆ M.carrier := by
    rintro _ ⟨t, htL, rfl⟩
    obtain ⟨htS, htl⟩ := hmemLv.mp htL
    exact TransitiveModel.pair_mem (ht TransitiveModel.omega_mem (en_mem_omega t))
      (ht hA (haOf t htS htl).1)
  obtain ⟨k, hkM, hk⟩ := PartitionForcing.finite_mem hKfin hKM
  have hkmem {x y : ZFSet.{u}} : ZFSet.pair x y ∈ k ↔ ∃ t ∈ Lv, x = en t ∧ y = aOf t := by
    rw [hk]
    constructor
    · rintro ⟨t, htL, he⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he.symm
      exact ⟨t, htL, rfl, rfl⟩
    · rintro ⟨t, htL, rfl, rfl⟩
      exact ⟨t, htL, rfl⟩
  have hkfun : IsFunction k := by
    refine ⟨fun x hx ↦ ?_, fun x y₁ y₂ h₁ h₂ ↦ ?_⟩
    · obtain ⟨t, -, rfl⟩ := (hk x).mp hx
      exact ⟨_, _, rfl⟩
    · obtain ⟨t₁, -, he₁, rfl⟩ := hkmem.mp h₁
      obtain ⟨t₂, -, he₂, rfl⟩ := hkmem.mp h₂
      rw [en_injective (he₁.symm.trans he₂)]
  have hdomk {x : ZFSet.{u}} : x ∈ dom k ↔ ∃ t ∈ Lv, x = en t := by
    rw [mem_dom]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨t, htL, rfl, -⟩ := hkmem.mp hy
      exact ⟨t, htL, rfl⟩
    · rintro ⟨t, htL, rfl⟩
      exact ⟨aOf t, hkmem.mpr ⟨t, htL, rfl, rfl⟩⟩
  have happk {t : List ℕ} (htL : t ∈ Lv) : apply k (en t) = aOf t :=
    apply_eq_of_mem hkfun (hkmem.mpr ⟨t, htL, rfl, rfl⟩)
  have hdomfin : (dom k).toSet.Finite := by
    refine ((Lv.finite_toSet).image (fun t ↦ (en t : ZFSet.{u}))).subset fun x hx ↦ ?_
    obtain ⟨t, htL, rfl⟩ := hdomk.mp hx
    exact ⟨t, htL, rfl⟩
  -- lift the strengthened tree
  have hS : FinTreeIteration.leAt N (zfNat n) (st S : ZFSet.{u}) T :=
    show IterLeAt N (zfNat n) (st S : ZFSet.{u}) T from
      ⟨hSP, hT, by
        have en' : de ℕ (zfNat.{u} n) = n := nt_zfNat n
        rw [rd_st, en']; exact hSle⟩
  have hs : ((FinTree.TreeIterLocal.stage M hξ).eval hG).Le (st S : ZFSet.{u}) T := by
    rw [FinTreeIteration.eval M hξ hG]
    exact FinTreeIteration.le hS
  obtain ⟨q, hq, hgq, hqS⟩ := FinTree.TreeIterLocal.lift_tree (hξ := hξ) hG hp hdp hgp hs
  have hdq := ((csIterPoset_le_iff (iterSpec M) hδ).mp hq).2.2.1 hdp
  have hqP := (mem_csIterP (iterSpec M) hδ).mp hq.mem_left
  have hn : zfNat n ∈ M.carrier := ht TransitiveModel.omega_mem (zfNat_mem_omega n)
  have hS' : FinTreeIteration.leAt N (zfNat n) (val G (apply q ξ)) (val G (apply p ξ)) := by
    rw [hqS]; exact hS
  obtain ⟨t₀, ht₀, hkeep⟩ := (FinTree.TreeIterLocal.keep_formula (hξ := hξ) _ hn
    (FinTree.TreeIterLocal.last_mem (hξ := hξ) hp hdp)).2 _
    (FinTree.TreeIterLocal.last_mem (hξ := hξ) hq.mem_left hdq) G hG hS'
  -- force the coverage of the level `ℓ` by the table
  have hqB := FinTree.TreeIterLocal.last_mem (hξ := hξ) hq.mem_left hdq
  have hσM : apply q ξ ∈ M.carrier := ht (FinTree.TreeIterLocal.stage M hξ).B_mem hqB
  have hσN : IsName (PreP M hξ).P (apply q ξ) := (FinTree.TreeIterLocal.stage M hξ).B_names _ hqB
  have hone : (PreP M hξ).one ∈ M.carrier := (PreP M hξ).one_mem
  have hchk {x : ZFSet.{u}} (hx : x ∈ M.carrier) :
      check (PreP M hξ).one x ∈ M.carrier ∧ IsName (PreP M hξ).P (check (PreP M hξ).one x) :=
    ⟨check_mem hone hx, isName_check (PreP M hξ).one_mem_P x⟩
  have hLG : (graph LongGe : ZFSet.{u}) ∈ M.carrier := iPar_mem 7
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hℓM : (en ℓ : ZFSet.{u}) ∈ M.carrier := ht hω (en_mem_omega ℓ)
  have hdkM : dom k ∈ M.carrier := dom_mem hkM
  let ρc : ℕ → ZFSet.{u}
    | 0 => apply q ξ
    | 1 => check (PreP M hξ).one (en ℓ)
    | 2 => check (PreP M hξ).one (graph LongGe)
    | 3 => check (PreP M hξ).one ZFSet.omega
    | _ => check (PreP M hξ).one (dom k)
  have hρc : ∀ i, ρc i ∈ M.carrier ∧ IsName (PreP M hξ).P (ρc i) := by
    intro i
    rcases i with _ | _ | _ | _ | i
    exacts [⟨hσM, hσN⟩, hchk hℓM, hchk hLG, hchk hω, hchk hdkM]
  have hvalc (H : Set ZFSet.{u}) (hH : IsGeneric (PreP M hξ) H) :
      CovD (val H (ρc 0)) (val H (ρc 1)) (val H (ρc 2)) (val H (ρc 3)) (val H (ρc 4)) ↔
        CovD (val H (apply q ξ)) (en ℓ) (graph LongGe) ZFSet.omega (dom k) := by
    have h0 : (PreP M hξ).one ∈ H := hH.one_mem
    show CovD (val H (apply q ξ)) (val H (check (PreP M hξ).one (en ℓ)))
      (val H (check (PreP M hξ).one (graph LongGe))) (val H (check (PreP M hξ).one ZFSet.omega))
      (val H (check (PreP M hξ).one (dom k))) ↔ _
    rw [val_check h0, val_check h0, val_check h0, val_check h0]
  have hcovG : CovD (val G (apply q ξ)) (en ℓ) (graph LongGe) ZFSet.omega (dom k) := by
    rw [hqS, covD_st]
    intro s hsS hsl
    exact hdomk.mpr ⟨s, hmemLv.mpr ⟨hsS, hsl⟩, rfl⟩
  obtain ⟨s₁, hs₁, hcov⟩ := exists_forces_pure (PreP M hξ) covD_pure
    (fun i ↦ (hρc i).1) (fun i ↦ (hρc i).2) hG ((hvalc G hG).mpr hcovG)
  -- the set of prefixes to avoid
  set TS := ThroughSet M hδ with hTSdef
  have hTSM : TS ∈ M.carrier := throughSet_mem M hδ
  have hRP : (SucP M hξ).P ∈ M.carrier := (SucP M hξ).P_mem
  have hqM : q ∈ M.carrier := ht hRP hq.mem_left
  have hξM : ξ ∈ M.carrier := ht (iterSpec M).κ_mem hξ
  set Pr : ZFSet.{u} := ZFSet.sep (fun x ↦ ∃ w ∈ (SucP M hξ).P, x = restrict w ξ ∧
      (SucP M hξ).Le w q ∧ ∃ t ∈ dom k, ZFSet.pair w (ZFSet.pair ξ t) ∈ TS ∧
        ∃ a ∈ A, ZFSet.pair t a ∉ k ∧ (SucP M hξ).Le w a) (PreP M hξ).P with hPrdef
  have hPrM : Pr ∈ M.carrier :=
    sep_mem_of_definable (by zfdef [definable_le (SucP M hξ)]) (PreP M hξ).P_mem
  have hthTS {w t : ZFSet.{u}} (hw : w ∈ (SucP M hξ).P) (htk : t ∈ dom k) :
      ZFSet.pair w (ZFSet.pair ξ t) ∈ TS ↔ ThroughC M hξ w t := by
    rw [hTSdef, pair_mem_throughSet]
    obtain ⟨t', -, rfl⟩ := hdomk.mp htk
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨⟨hw, hξδ, en_mem_omega t'⟩, hξ, h⟩⟩
  have hPrG : ∀ x ∈ Pr, x ∉ G := by
    intro x hx hxG
    obtain ⟨-, w, hw, rfl, hwq, t, htk, hwt, a, haA, hta, hwa⟩ := ZFSet.mem_sep.mp hx
    have hth := (hthTS hw htk).mp hwt
    obtain ⟨t', htL, rfl⟩ := hdomk.mp htk
    obtain ⟨htS, htl⟩ := hmemLv.mp htL
    obtain ⟨hbA, hbg, hcb⟩ := haOf t' htS htl
    have hdw := ((csIterPoset_le_iff (iterSpec M) hδ).mp hwq).2.2.1 hdq
    have hwq' := FinTree.TreeIterLocal.eval_order (hξ := hξ) hG hwq hdq hxG
    have hwa' := FinTree.TreeIterLocal.eval_order (hξ := hξ) hG hwa (hd a haA) hxG
    rw [FinTreeIteration.eval M hξ hG, hqS] at hwq'
    rw [FinTreeIteration.eval M hξ hG] at hwa'
    obtain ⟨W, hWR, hWc, hWe⟩ := mem_iterPoset_P.mp hwq'.mem_left
    have hwq'' := hwq'
    rw [hWe] at hwq''
    obtain ⟨-, -, -, -, hWS⟩ := iterPoset_le_st.mp hwq''
    have hWcone : W ⊆ CappedNorm.cone S t' := by
      have hall := hth.2 G hG hxG
      rw [hWe] at hall
      have hcmp : CmpAllD (st W : ZFSet.{u}) (en t') (graph IsPre) := hall
      exact fun s hs ↦ ⟨hWS hs, ((cmpAllD_st W t').mp hcmp hs).2⟩
    have hWb : (iterPoset N).Le (val G (apply w ξ)) (val G (apply (aOf t') ξ)) := by
      rw [hWe]
      exact (iterPoset_le_st.mpr ⟨hWR, real_cone hSR t', hWc, hSc.cone htS, hWcone⟩).trans hcb
    have hag : restrict a ξ ∈ G := by
      have hr := csIter_le_restrict (iterSpec M) hξ' hδ hwa
      exact hG.upward hxG hr.mem_right hr
    have hcomp : (SucP M hξ).Compat a (aOf t') := by
      refine FinTree.TreeIterLocal.lift_compat (hξ := hξ) hG (ha.1 haA) (hd a haA) hag (ha.1 hbA)
        (hd _ hbA) hbg ?_
      rw [FinTreeIteration.eval M hξ hG]
      exact ⟨_, hwa'.mem_left, hwa', hWb⟩
    by_cases he : a = aOf t'
    · exact hta (he ▸ hkmem.mpr ⟨t', htL, rfl, rfl⟩)
    · exact ha.2 a haA _ hbA he hcomp
  -- strengthen the prefix inside the generic
  obtain ⟨s₂, hs₂G, hs₂q, hs₂t⟩ := hG.directed hgq ht₀
  obtain ⟨s, hsG, hss₂, hss₁⟩ := hG.directed hs₂G hs₁
  obtain ⟨v, hvG, hvs, hvPr⟩ := FinTree.TreeIterLocal.avoid hG hsG hPrM hPrG
  have hvq : (PreP M hξ).Le v (restrict q ξ) := hvs.trans (hss₂.trans hs₂q)
  obtain ⟨hr, hres, hrq, -⟩ := csIterConcat_props (iterSpec M) hξ' hδ hξs (hG.subset hvG)
    hq.mem_left hvq
  set r := csIterConcat v ξ q with hrdef
  have he : apply r ξ = apply q ξ := CSIter.concat_apply hqP.2.1
    ((mem_csIterP (iterSpec M) hδ).mp hr).2.1 hdq (ZFSet.mem_irrefl ξ)
  have hdr : ξ ∈ dom r := ((csIterPoset_le_iff (iterSpec M) hδ).mp hrq).2.2.1 hdq
  refine ⟨r, hrq.trans hq, fun H hH hh ↦ ?_, k, hkM, hkfun, hdomfin, fun t htk ↦ ?_,
    fun w hw ↦ ?_, fun t htk w hw hwt a haA hwa ↦ ?_⟩
  · -- keep
    rw [he]
    rw [hres] at hh
    exact hkeep H hH (hH.upward hh (hG.subset ht₀) (hvs.trans (hss₂.trans hs₂t)))
  · obtain ⟨t', htL, rfl⟩ := hdomk.mp htk
    obtain ⟨htS, htl⟩ := hmemLv.mp htL
    refine ⟨en_mem_st.mpr (hSc.1.full htS), ?_⟩
    rw [happk htL]
    exact (haOf t' htS htl).1
  · -- completeness: cut the tree of `w` to a cone at height `ℓ`
    have hwP := (mem_csIterP (iterSpec M) hδ).mp hw.mem_left
    have hdw : ξ ∈ dom w := ((csIterPoset_le_iff (iterSpec M) hδ).mp hw).2.2.1 hdr
    have hwξ := (csIter_le_restrict (iterSpec M) hξ' hδ (.refl hw.mem_left)).mem_left
    obtain ⟨H, hH, hwH⟩ := exists_generic M (PreP M hξ) hwξ
    have : TransitiveModel (M.extend _ hH).carrier := (M.extend _ hH).model
    have hwr := csIter_le_restrict (iterSpec M) hξ' hδ hw
    rw [hres] at hwr
    have hs₁H : s₁ ∈ H := hH.upward hwH (hG.subset hs₁) (hwr.trans (hvs.trans hss₁))
    have hcovH := (hvalc H hH).mp (hcov H hH hs₁H)
    have hWo := FinTree.TreeIterLocal.eval_order (hξ := hξ) hH hw hdr hwH
    rw [FinTreeIteration.eval M hξ hH, he] at hWo
    obtain ⟨W, hWR, hWc, hWe⟩ := mem_iterPoset_P.mp hWo.mem_left
    obtain ⟨Q, hQR, hQc, hQe⟩ := mem_iterPoset_P.mp hWo.mem_right
    have hWo' := hWo
    rw [hWe, hQe] at hWo'
    obtain ⟨-, -, -, -, hWQ⟩ := iterPoset_le_st.mp hWo'
    rw [hQe, covD_st] at hcovH
    obtain ⟨t', ht'W, ht'l⟩ := hWc.1.exists_level ℓ
    have ht'k : (en t' : ZFSet.{u}) ∈ dom k := hcovH t' (hWQ ht'W) ht'l
    have hcc : pNorm.IsCond (CappedNorm.cone W t') := hWc.cone ht'W
    have hcle : ((FinTree.TreeIterLocal.stage M hξ).eval hH).Le
        (st (CappedNorm.cone W t') : ZFSet.{u}) (val H (apply w ξ)) := by
      rw [FinTreeIteration.eval M hξ hH, hWe]
      exact iterPoset_le_st.mpr ⟨real_cone hWR t', hWR, hcc, hWc, CappedNorm.cone_subset⟩
    obtain ⟨w₁, hw₁, hw₁H, hw₁e⟩ := FinTree.TreeIterLocal.lift_tree (hξ := hξ) hH hw.mem_left hdw hwH hcle
    have hdw₁ := ((csIterPoset_le_iff (iterSpec M) hδ).mp hw₁).2.2.1 hdw
    have hw₁B := FinTree.TreeIterLocal.last_mem (hξ := hξ) hw₁.mem_left hdw₁
    have hIP : (graph IsPre : ZFSet.{u}) ∈ M.carrier := iPar_mem 5
    have htM : (en t' : ZFSet.{u}) ∈ M.carrier := ht hω (en_mem_omega t')
    let ρt : ℕ → ZFSet.{u}
      | 0 => apply w₁ ξ
      | 1 => check (PreP M hξ).one (en t')
      | _ => check (PreP M hξ).one (graph IsPre)
    have hρt : ∀ i, ρt i ∈ M.carrier ∧ IsName (PreP M hξ).P (ρt i) := by
      intro i
      rcases i with _ | _ | i
      exacts [⟨ht (FinTree.TreeIterLocal.stage M hξ).B_mem hw₁B,
        (FinTree.TreeIterLocal.stage M hξ).B_names _ hw₁B⟩, hchk htM, hchk hIP]
    have hvalt (H' : Set ZFSet.{u}) (hH' : IsGeneric (PreP M hξ) H') :
        CmpAllD (val H' (ρt 0)) (val H' (ρt 1)) (val H' (ρt 2)) ↔
          CmpAllD (val H' (apply w₁ ξ)) (en t') (graph IsPre) := by
      have h0 : (PreP M hξ).one ∈ H' := hH'.one_mem
      show CmpAllD (val H' (apply w₁ ξ)) (val H' (check (PreP M hξ).one (en t')))
        (val H' (check (PreP M hξ).one (graph IsPre))) ↔ _
      rw [val_check h0, val_check h0]
    have hcH : CmpAllD (val H (apply w₁ ξ)) (en t') (graph IsPre) := by
      rw [hw₁e, cmpAllD_st]
      intro x hx
      exact ⟨hx, hx.2⟩
    obtain ⟨s₃, hs₃H, hs₃⟩ := exists_forces_pure (PreP M hξ) cmpAllD_pure
      (fun i ↦ (hρt i).1) (fun i ↦ (hρt i).2) hH ((hvalt H hH).mpr hcH)
    obtain ⟨s₄, hs₄H, hs₄₃, hs₄w⟩ := hH.directed hs₃H hw₁H
    obtain ⟨hw₂, hres₂, hw₂₁, -⟩ := csIterConcat_props (iterSpec M) hξ' hδ hξs (hH.subset hs₄H)
      hw₁.mem_left hs₄w
    have he₂ : apply (csIterConcat s₄ ξ w₁) ξ = apply w₁ ξ := CSIter.concat_apply
      ((mem_csIterP (iterSpec M) hδ).mp hw₁.mem_left).2.1
      ((mem_csIterP (iterSpec M) hδ).mp hw₂).2.1 hdw₁ (ZFSet.mem_irrefl ξ)
    refine ⟨_, hw₂₁.trans hw₁, _, ht'k, ?_, fun H' hH' hh ↦ ?_⟩
    · exact ((csIterPoset_le_iff (iterSpec M) hδ).mp hw₂₁).2.2.1 hdw₁
    · rw [hres₂] at hh
      rw [he₂]
      have h := (hvalt H' hH').mp (hs₃ H' hH' (hH'.upward hh (hH.subset hs₃H) hs₄₃))
      exact h
  · -- soundness
    by_contra hne
    obtain ⟨w₁, hw₁, hw₁w, hw₁a⟩ := hwa
    have hw₁r := hw₁w.trans hw
    have hth₁ := throughC_mono hδ hξ hw₁w hwt
    have hmem : restrict w₁ ξ ∈ Pr := by
      refine ZFSet.mem_sep.mpr ⟨(csIter_le_restrict (iterSpec M) hξ' hδ (.refl hw₁)).mem_left,
        w₁, hw₁, rfl, hw₁r.trans hrq, t, htk, (hthTS hw₁ htk).mpr hth₁, a, haA,
        fun hta ↦ hne (apply_eq_of_mem hkfun hta).symm, hw₁a⟩
    have hle := csIter_le_restrict (iterSpec M) hξ' hδ hw₁r
    rw [hres] at hle
    exact hvPr _ hmem ⟨_, hle.mem_left, hle, .refl hle.mem_left⟩

end Successor

/-! ### Finite index sets and tuples -/

section Tuples

/-- The ZF set of a finite set of sets. -/
noncomputable def finZ (F : Finset ZFSet.{u}) : ZFSet.{u} := F.toList.foldr insert ∅

theorem mem_foldr_insert (l : List ZFSet.{u}) (x : ZFSet.{u}) :
    x ∈ l.foldr insert (∅ : ZFSet.{u}) ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ZFSet.mem_insert_iff, ih]

theorem mem_finZ {F : Finset ZFSet.{u}} {x : ZFSet.{u}} : x ∈ finZ F ↔ x ∈ F := by
  unfold finZ
  rw [mem_foldr_insert, Finset.mem_toList]

theorem finZ_mem {V : Set ZFSet.{u}} [TransitiveModel V] {F : Finset ZFSet.{u}}
    (hF : ∀ x ∈ F, x ∈ V) : finZ F ∈ V := by
  unfold finZ
  have h : ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ V) → l.foldr insert (∅ : ZFSet.{u}) ∈ V := by
    intro l
    induction l with
    | nil => exact fun _ ↦ TransitiveModel.empty_mem V
    | cons a l ih =>
      intro hl
      exact TransitiveModel.insert_mem (hl a (List.mem_cons.mpr (.inl rfl)))
        (ih fun x hx ↦ hl x (List.mem_cons.mpr (.inr hx)))
  exact h _ fun x hx ↦ hF x (Finset.mem_toList.mp hx)

theorem finZ_erase [DecidableEq ZFSet.{u}] {F : Finset ZFSet.{u}} {ξ : ZFSet.{u}} (hξ : ξ ∈ F) :
    finZ F = insert ξ (finZ (F.erase ξ)) := by
  refine ZFSet.ext fun x ↦ ?_
  rw [ZFSet.mem_insert_iff, mem_finZ, mem_finZ, Finset.mem_erase]
  by_cases h : x = ξ
  · subst x; simp [hξ]
  · simp [h]

/-- Extending a function by one new point. -/
theorem isFunc_insert_pair {A B g x y : ZFSet.{u}} (hg : ZFSet.IsFunc A B g) (hx : x ∉ A)
    (hy : y ∈ B) : ZFSet.IsFunc (insert x A) B (insert (ZFSet.pair x y) g) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert _ _, hy⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hg.1 hz)
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_of_mem _ ha, hb⟩
  · rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · refine ⟨y, ZFSet.mem_insert _ _, fun w hw ↦ ?_⟩
      rcases ZFSet.mem_insert_iff.mp hw with he | hw
      · exact (ZFSet.pair_inj.mp he).2
      · exact absurd (ZFSet.pair_mem_prod.mp (hg.1 hw)).1 hx
    · obtain ⟨w, hw, hu⟩ := hg.2 z hz
      refine ⟨w, ZFSet.mem_insert_of_mem _ hw, fun w' hw' ↦ ?_⟩
      rcases ZFSet.mem_insert_iff.mp hw' with he | hw'
      · exact absurd ((ZFSet.pair_inj.mp he).1 ▸ hz) hx
      · exact hu w' hw'

/-- In `insert (x, y) g` with `x ∉ dom`, the value at `x` is `y`. -/
theorem eq_of_pair_mem_insert {A B g x y y' : ZFSet.{u}} (hg : g ⊆ A.prod B) (hx : x ∉ A)
    (h : ZFSet.pair x y' ∈ insert (ZFSet.pair x y) g) : y' = y := by
  rcases ZFSet.mem_insert_iff.mp h with he | h
  · exact (ZFSet.pair_inj.mp he).2
  · exact absurd (ZFSet.pair_mem_prod.mp (hg h)).1 hx

/-- In `insert (x, y) g`, a pair at another point lies in `g`. -/
theorem mem_of_pair_mem_insert {g x y a b : ZFSet.{u}} (hne : a ≠ x)
    (h : ZFSet.pair a b ∈ insert (ZFSet.pair x y) g) : ZFSet.pair a b ∈ g := by
  rcases ZFSet.mem_insert_iff.mp h with he | h
  · exact absurd (ZFSet.pair_inj.mp he).1 hne
  · exact h

/-- The tail `g` is recovered from `insert (x, y) g` when `x ∉ dom g`. -/
theorem insert_pair_inj {A B g g' x y y' : ZFSet.{u}} (hg : g ⊆ A.prod B) (hg' : g' ⊆ A.prod B)
    (hx : x ∉ A) (h : insert (ZFSet.pair x y) g = insert (ZFSet.pair x y') g') :
    y = y' ∧ g = g' := by
  have hm : ZFSet.pair x y ∈ insert (ZFSet.pair x y') g' := by
    rw [← h]; exact ZFSet.mem_insert _ _
  have hy : y = y' := (eq_of_pair_mem_insert hg' hx hm)
  subst hy
  refine ⟨rfl, ?_⟩
  ext z
  constructor
  · intro hz
    have hz' : z ∈ insert (ZFSet.pair x y) g' := by
      rw [← h]; exact ZFSet.mem_insert_of_mem _ hz
    rcases ZFSet.mem_insert_iff.mp hz' with rfl | hz'
    · exact absurd (ZFSet.pair_mem_prod.mp (hg hz)).1 hx
    · exact hz'
  · intro hz
    have hz' : z ∈ insert (ZFSet.pair x y) g := by
      rw [h]; exact ZFSet.mem_insert_of_mem _ hz
    rcases ZFSet.mem_insert_iff.mp hz' with rfl | hz'
    · exact absurd (ZFSet.pair_mem_prod.mp (hg' hz)).1 hx
    · exact hz'

/-- A function with finite domain is finite. -/
theorem finite_of_isFunction {f : ZFSet.{u}} (hf : IsFunction f) (hd : (dom f).toSet.Finite) :
    f.toSet.Finite := by
  refine (hd.image fun a ↦ ZFSet.pair a (apply f a)).subset fun z hz ↦ ?_
  obtain ⟨a, b, rfl⟩ := hf.1 z hz
  exact ⟨a, mem_dom.mpr ⟨b, hz⟩, by simp only [apply_eq_of_mem hf hz]⟩

/-- The pairs `(g, e)` of a finite relation form a finite set. -/
theorem finite_pairs {f : ZFSet.{u}} (hf : f.toSet.Finite) :
    {ge : ZFSet.{u} × ZFSet.{u} | ZFSet.pair ge.1 ge.2 ∈ f}.Finite :=
  Set.Finite.preimage (f := fun ge : ZFSet.{u} × ZFSet.{u} ↦ ZFSet.pair ge.1 ge.2)
    (fun x _ y _ h ↦ Prod.ext (ZFSet.pair_inj.mp h).1 (ZFSet.pair_inj.mp h).2) hf

end Tuples

/-! ### Combinatorial tables -/

section CTab

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- `w` passes through the tuple `f` at every coordinate of `F` (through the ground set of
`ThroughC` triples). -/
def ThAll (w F f : ZFSet.{u}) : Prop :=
  ∀ η ∈ F, ∃ t ∈ ZFSet.omega.{u}, ZFSet.pair η t ∈ f ∧
    ZFSet.pair w (ZFSet.pair η t) ∈ ThroughSet M hβ

/-- A combinatorial table at `c` for the coordinates `F` with entries in `D`: below `c` every
condition can be strengthened onto an entry, and an entry is compatible with every condition
passing through it. -/
def CTab (c F tab D : ZFSet.{u}) : Prop :=
  IsTable M F tab ∧ (∀ f ∈ dom tab, ∃ e ∈ D, ZFSet.pair f e ∈ tab) ∧
    (∀ w ∈ (csIterPoset M (iterSpec M) hβ).P, (csIterPoset M (iterSpec M) hβ).Le w c →
      ∃ w' ∈ (csIterPoset M (iterSpec M) hβ).P, (csIterPoset M (iterSpec M) hβ).Le w' w ∧
        ∃ f ∈ dom tab, ThAll M hβ w' F f) ∧
    (∀ f ∈ dom tab, ∀ e ∈ D, ZFSet.pair f e ∈ tab →
      ∀ w ∈ (csIterPoset M (iterSpec M) hβ).P, (csIterPoset M (iterSpec M) hβ).Le w c →
        ThAll M hβ w F f → ∃ z ∈ (csIterPoset M (iterSpec M) hβ).P,
          (csIterPoset M (iterSpec M) hβ).Le z w ∧ (csIterPoset M (iterSpec M) hβ).Le z e)

theorem definable_ctab {F D : ZFSet.{u}} (hF : F ∈ M.carrier) (hD : D ∈ M.carrier) :
    Definable2 M.carrier (fun c tab ↦ CTab M hβ c F tab D) := by
  have : TransitiveModel M.carrier := M.model
  have hTS : ThroughSet M hβ ∈ M.carrier := throughSet_mem M hβ
  have hPP : (csIterPoset M (iterSpec M) hβ).P ∈ M.carrier := (csIterPoset M (iterSpec M) hβ).P_mem
  have hIT : Definable2 M.carrier (IsTable M) := definable_isTable M
  unfold CTab ThAll
  zfdef [definable_le (csIterPoset M (iterSpec M) hβ), hIT]

variable {M hβ}

theorem thAll_iff {w F f : ZFSet.{u}} (hw : w ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hf : ZFSet.IsFunc F (st pNorm.Full : ZFSet.{u}) f) :
    ThAll M hβ w F f ↔ ∀ η ∈ F, ∃ hη : η ∈ aleph2In M.carrier, ThroughC M hη w (apply f η) := by
  have hfun := isFunction_of_isFunc hf
  unfold ThAll
  refine forall₂_congr fun η hη ↦ ⟨?_, ?_⟩
  · rintro ⟨t, -, hηt, hmem⟩
    obtain ⟨-, hη', hth⟩ := (pair_mem_throughSet M hβ).mp hmem
    rw [apply_eq_of_mem hfun hηt]
    exact ⟨hη', hth⟩
  · rintro ⟨hη', hth⟩
    obtain ⟨y, hy, -⟩ := hf.2 η hη
    have hyω : y ∈ ZFSet.omega.{u} := st_subset _ (ZFSet.pair_mem_prod.mp (hf.1 hy)).2
    rw [apply_eq_of_mem hfun hy] at hth
    refine ⟨y, hyω, hy, (pair_mem_throughSet M hβ).mpr ⟨⟨hw, ?_, hyω⟩, hη', hth⟩⟩
    exact ((mem_csIterP (iterSpec M) hβ).mp hw).2.2.1 hth.1

theorem thAll_mono {w w' F f : ZFSet.{u}} (h : (csIterPoset M (iterSpec M) hβ).Le w' w)
    (hth : ThAll M hβ w F f) : ThAll M hβ w' F f := by
  intro η hη
  obtain ⟨t, ht, hηt, hmem⟩ := hth η hη
  obtain ⟨⟨-, hηβ, -⟩, hη', hc⟩ := (pair_mem_throughSet M hβ).mp hmem
  exact ⟨t, ht, hηt, (pair_mem_throughSet M hβ).mpr
    ⟨⟨h.mem_left, hηβ, ht⟩, hη', throughC_mono hβ hη' h hc⟩⟩

/-- A combinatorial table gives a reading along the generic branches. -/
theorem ctab_generic {c F tab D : ZFSet.{u}} (hctab : CTab M hβ c F tab D)
    (hFM : F ∈ M.carrier) {F₀ : Finset ZFSet.{u}} (hF₀ : F = finZ F₀)
    {G : Set ZFSet.{u}} (hG : IsGeneric (csIterPoset M (iterSpec M) hβ) G) (hc : c ∈ G) :
    (∃ f ∈ dom tab, OnBranch M G F f) ∧
      ∀ f ∈ dom tab, OnBranch M G F f → apply tab f ∈ G := by
  classical
  have : TransitiveModel M.carrier := M.model
  set P := csIterPoset M (iterSpec M) hβ with hPdef
  obtain ⟨hIT, hent, hcomp, hsound⟩ := hctab
  obtain ⟨htabM, htabf, -, hkeys⟩ := hIT
  have hTS : ThroughSet M hβ ∈ M.carrier := throughSet_mem M hβ
  have hdomM : dom tab ∈ M.carrier := dom_mem htabM
  have hPP : P.P ∈ M.carrier := P.P_mem
  have honb {w f : ZFSet.{u}} (hw : w ∈ G) (hf : f ∈ dom tab) (hth : ThAll M hβ w F f) :
      OnBranch M G F f := by
    intro η hη
    obtain ⟨hη', hc'⟩ := (thAll_iff (hG.subset hw) (hkeys f hf)).mp hth η hη
    exact ⟨hη', w, hw, hc'⟩
  refine ⟨?_, fun f hf hob ↦ ?_⟩
  · have hQ : Definable1 M.carrier (fun w ↦ ∃ f ∈ dom tab, ThAll M hβ w F f) := by
      unfold ThAll; zfdef
    obtain ⟨w, hwG, ⟨f, hf, hth⟩, -⟩ := hG.meets_definable_denseBelow hc hQ fun q hq hqc ↦ by
      obtain ⟨w', hw', hw'q, f, hf, hth⟩ := hcomp q hq hqc
      exact ⟨w', hw', hw'q, f, hf, hth⟩
    exact ⟨f, hf, honb hwG hf hth⟩
  · -- a common strengthening through all the coordinates
    have hcommon : ∀ X : Finset ZFSet.{u}, (∀ η ∈ X, η ∈ F) → ∃ w ∈ G, P.Le w c ∧
        ∀ η ∈ X, ∃ hη : η ∈ aleph2In M.carrier, ThroughC M hη w (apply f η) := by
      intro X
      induction X using Finset.induction_on with
      | empty => exact fun _ ↦ ⟨c, hc, .refl (hG.subset hc), by simp⟩
      | @insert η X _ ih =>
        intro hX
        obtain ⟨w, hwG, hwc, hw⟩ := ih fun x hx ↦ hX x (Finset.mem_insert_of_mem hx)
        obtain ⟨hη', r, hrG, hr⟩ := hob η (hX η (Finset.mem_insert_self _ _))
        obtain ⟨z, hzG, hzw, hzr⟩ := hG.directed hwG hrG
        refine ⟨z, hzG, hzw.trans hwc, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hη', throughC_mono hβ hη' hzr hr⟩
        · obtain ⟨hx', hc'⟩ := hw x hx
          exact ⟨hx', throughC_mono hβ hx' hzw hc'⟩
    obtain ⟨w, hwG, hwc, hw⟩ := hcommon F₀ fun η hη ↦ by rw [hF₀]; exact mem_finZ.mpr hη
    have hth : ThAll M hβ w F f := (thAll_iff (hG.subset hwG) (hkeys f hf)).mpr
      fun η hη ↦ hw η (mem_finZ.mp (by rw [← hF₀]; exact hη))
    obtain ⟨e, heD, hfe⟩ := hent f hf
    have he : apply tab f = e := apply_eq_of_mem htabf hfe
    rw [he]
    have heP : e ∈ P.P := by
      obtain ⟨z, -, -, hze⟩ := hsound f hf e heD hfe w (hG.subset hwG) hwc hth
      exact hze.mem_right
    have heM : e ∈ M.carrier := TransitiveModel.trans hPP heP
    have hQ : Definable1 M.carrier (fun z ↦ P.Le z e ∨ ¬ ∃ y ∈ P.P, P.Le y z ∧ P.Le y e) := by
      zfdef [definable_le P]
    obtain ⟨z, hzG, hz, hzw⟩ := hG.meets_definable_denseBelow hwG hQ fun q hq hqw ↦ by
      by_cases hcq : ∃ y ∈ P.P, P.Le y q ∧ P.Le y e
      · obtain ⟨y, hy, hyq, hye⟩ := hcq
        exact ⟨y, hy, hyq, .inl hye⟩
      · exact ⟨q, hq, .refl hq, .inr hcq⟩
    rcases hz with hze | hinc
    · exact hG.upward hzG heP hze
    · obtain ⟨y, hy, hyz, hye⟩ := hsound f hf e heD hfe z (hG.subset hzG) (hzw.trans hwc)
        (thAll_mono hzw hth)
      exact (hinc ⟨y, hy, hyz, hye⟩).elim

end CTab

/-! ### Lemma `iteration` with tables -/

section Localize

/-- **Lemma `iteration` with tables.** Below `p`, for a set `D ∈ M` predense below `p` and a finite
`F ⊆ dom p`, there are `q ≤ p` keeping level `n` at every coordinate of `F` and a combinatorial
table at `q` for the coordinates `F` with entries in `D`. -/
theorem iter_keep_ctab (M : CTM.{u}) {β p D : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hp : p ∈ (csIterPoset M (iterSpec M) hβ).P) (n : ℕ) (F : Finset ZFSet.{u})
    (hF : ∀ ξ ∈ F, ξ ∈ dom p) (hD : D ∈ M.carrier)
    (hd : IsPredenseBelow (csIterPoset M (iterSpec M) hβ) D p) :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q p ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F → TreeIterKeep M hξ (zfNat.{u} n) q p) ∧
      ∃ tab, CTab M hβ q (finZ F) tab D := by
  classical
  have : TransitiveModel M.carrier := M.model
  have ht := M.model.trans
  let S := iterSpec M
  let P := csIterPoset M S hβ
  have hTS : ThroughSet M hβ ∈ M.carrier := throughSet_mem M hβ
  have hPP : P.P ∈ M.carrier := P.P_mem
  induction F using Finset.strongInductionOn generalizing p with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · -- no protected coordinate: decide
      obtain ⟨a, ha, q, -, hqp, hqa⟩ := hd p (.refl hp)
      have haM : a ∈ M.carrier := ht hD ha
      have hfz : finZ (∅ : Finset ZFSet.{u}) = ∅ :=
        ZFSet.ext fun x ↦ by simp [mem_finZ]
      have hdom0 {f : ZFSet.{u}} (hf : f ∈ dom (insert (ZFSet.pair ∅ a) ∅)) : f = ∅ := by
        obtain ⟨b, hb⟩ := mem_dom.mp hf
        rcases ZFSet.mem_insert_iff.mp hb with he | hb
        · exact (ZFSet.pair_inj.mp he).1
        · exact absurd hb (ZFSet.notMem_empty _)
      have hmem0 : ZFSet.pair ∅ a ∈ (insert (ZFSet.pair ∅ a) ∅ : ZFSet.{u}) := ZFSet.mem_insert _ _
      refine ⟨q, hqp, by simp, insert (ZFSet.pair ∅ a) ∅, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact TransitiveModel.insert_mem
          (TransitiveModel.pair_mem (TransitiveModel.empty_mem _) haM) (TransitiveModel.empty_mem _)
      · refine ⟨fun z hz ↦ ?_, fun x y₁ y₂ h₁ h₂ ↦ ?_⟩
        · rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
          · exact ⟨_, _, rfl⟩
          · exact absurd hz (ZFSet.notMem_empty _)
        · rcases ZFSet.mem_insert_iff.mp h₁ with he₁ | h₁
          · rcases ZFSet.mem_insert_iff.mp h₂ with he₂ | h₂
            · exact (ZFSet.pair_inj.mp he₁).2.trans (ZFSet.pair_inj.mp he₂).2.symm
            · exact absurd h₂ (ZFSet.notMem_empty _)
          · exact absurd h₁ (ZFSet.notMem_empty _)
      · exact (Set.finite_singleton (∅ : ZFSet.{u})).subset fun f hf ↦ hdom0 hf
      · intro f hf
        rw [hdom0 hf, hfz]
        exact ⟨fun z hz ↦ absurd hz (ZFSet.notMem_empty _), fun z hz ↦ absurd hz (ZFSet.notMem_empty _)⟩
      · intro f hf
        rw [hdom0 hf]
        exact ⟨a, ha, hmem0⟩
      · intro w hw hwq
        refine ⟨w, hw, .refl hw, ∅, mem_dom.mpr ⟨a, hmem0⟩, ?_⟩
        rw [hfz]
        intro η hη
        exact absurd hη (ZFSet.notMem_empty _)
      · intro f _ e _ hfe w hw hwq _
        have hea : e = a := by
          rcases ZFSet.mem_insert_iff.mp hfe with he | h
          · exact (ZFSet.pair_inj.mp he).2
          · exact absurd h (ZFSet.notMem_empty _)
        subst hea
        exact ⟨w, hw, .refl hw, hwq.trans hqa⟩
    -- the least protected coordinate
    let X : Set Ordinal.{u} := {r | ∃ ξ ∈ F, ξ.rank = r}
    have hx : X.Nonempty := by
      obtain ⟨ξ, hξ⟩ := hne
      exact ⟨ξ.rank, ξ, hξ, rfl⟩
    obtain ⟨ξ, hξF, hmin⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) X hx
    have hpM : p ∈ M.carrier := ht hPP hp
    have hdξ := hF _ hξF
    have hξβ := ((mem_csIterP S hβ).mp hp).2.2.1 hdξ
    have hξ := csIter_subset_kappa S hβ hξβ
    let δ := insert ξ ξ
    have hδ := FinTree.TreeIterLocal.succ_mem M hξ
    have hδβ : δ ⊆ β := by
      intro η hη
      rcases ZFSet.mem_insert_iff.mp hη with rfl | h
      · exact hξβ
      exact (csIter_isOrdinal S hβ).isTransitive _ hξβ h
    have hξM : ξ ∈ M.carrier := ht (dom_mem hpM) hdξ
    have hδM : δ ∈ M.carrier := TransitiveModel.insert_mem hξM hξM
    have hξδ : ξ ∈ δ := ZFSet.mem_insert _ _
    have hξs : ξ ⊆ δ := fun _ h ↦ ZFSet.mem_insert_of_mem _ h
    let E := F.erase ξ
    have hE : ∀ η ∈ E, η ∈ dom p ∧ η ∉ δ := by
      intro η hη
      obtain ⟨hne, h⟩ := Finset.mem_erase.mp hη
      refine ⟨hF η h, fun h' ↦ ?_⟩
      rcases ZFSet.mem_insert_iff.mp h' with he | he
      · exact hne he
      exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) X
        ⟨η, h, rfl⟩ (hmin ▸ ZFSet.rank_lt_of_mem he)
    have hξE : ξ ∉ finZ E := fun h ↦ Finset.notMem_erase ξ F (mem_finZ.mp h)
    have hFE : finZ E ∈ M.carrier :=
      finZ_mem fun x hx ↦ ht (dom_mem hpM) (hE x hx).1
    have hFF : finZ F = insert ξ (finZ E) := finZ_erase hξF
    let R := SucP M hξ
    have hRP : R.P ∈ M.carrier := R.P_mem
    have hCT := definable_ctab M hβ hFE hD
    have hPr := FinTree.TreeIterLocal.definable_protected hp n E (fun η h ↦ (hE η h).1)
    have hrel : Definable2 M.carrier (fun a v ↦ a = restrict v δ ∧
        FinTree.TreeIterLocal.Protected M hβ n E p v ∧
        ∃ tab ∈ M.carrier, CTab M hβ v (finZ E) tab D) := by
      zfdef [hPr, hCT]
    let A0 := ZFSet.sep (fun a ↦ ∃ v ∈ P.P, a = restrict v δ ∧
        FinTree.TreeIterLocal.Protected M hβ n E p v ∧
        ∃ tab ∈ M.carrier, CTab M hβ v (finZ E) tab D) R.P
    have hA0_mem : A0 ∈ M.carrier := sep_mem_of_definable (by zfdef [hrel]) hRP
    have hA0_dense : R.IsDenseBelow (restrict p δ) A0 := by
      intro r hr hrp
      obtain ⟨hu, hur, hup, -⟩ := csIterConcat_props S hδ hβ hδβ hr hp hrp
      have hdom := ((csIterPoset_le_iff S hβ).mp hup).2.2.1
      obtain ⟨v, hv, hk, tab, hct⟩ := ih E (Finset.erase_ssubset hξF) hu
        (fun η h ↦ hdom (hE η h).1) (fun z hz ↦ hd z (hz.trans hup))
      have hle := csIter_le_restrict S hδ hβ hv
      rw [hur] at hle
      have hk' : FinTree.TreeIterLocal.Protected M hβ n E p v := by
        refine ⟨hv.trans hup, fun η hη hηE G hG hg ↦ ?_⟩
        have h := hk η hη hηE G hG hg
        rw [CSIter.concat_apply ((mem_csIterP S hβ).mp hp).2.1 ((mem_csIterP S hβ).mp hu).2.1
          (hE η hηE).1 (hE η hηE).2] at h
        exact h
      exact ⟨_, ZFSet.mem_sep.mpr ⟨hle.mem_left, v, hv.mem_left, rfl, hk', tab, hct.1.1, hct⟩, hle⟩
    have hpR := (csIter_le_restrict S hδ hβ (.refl hp)).mem_left
    have hdR : ξ ∈ dom (restrict p δ) := by
      rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hdξ, hξδ⟩
    obtain ⟨A, hA, hAA0, hmax⟩ := exists_max_antichain_in_subset R hA0_mem ZFSet.sep_subset
    obtain ⟨hAM, ha⟩ := (mem_antichainsIn R).mp hA
    have hpredA : IsPredenseBelow R A (restrict p δ) := by
      intro a h
      obtain ⟨b, hb, hba⟩ := hA0_dense a h.mem_left h
      obtain ⟨c, hc, w, hw, hwb, hwc⟩ := hmax b hb
      exact ⟨c, hc, w, hw, hwb.trans hba, hwc⟩
    have hda : ∀ a ∈ A, ξ ∈ dom a := fun a haA ↦ by
      obtain ⟨_, v, -, rfl, hv, -⟩ := ZFSet.mem_sep.mp (hAA0 haA)
      exact ((csIterPoset_le_iff S hδ).mp (csIter_le_restrict S hδ hβ hv.1)).2.2.1 hdR
    obtain ⟨r, hr, hrk, k, hkM, hkfun, hkfin, hkA, hkcomp, hksound⟩ :=
      cone_successor (hξ := hξ) hpR hdR hAM ha hda hpredA n
    -- the finitely many prefixes used by the table at `ξ`
    let CK : Set ZFSet.{u} := (fun t ↦ apply k t) '' (dom k).toSet
    have hCKfin : CK.Finite := hkfin.image _
    have hCKA : CK ⊆ A := by
      rintro _ ⟨t, htk, rfl⟩
      exact (hkA t htk).2
    obtain ⟨C, hCM, hC⟩ := PartitionForcing.finite_mem hCKfin fun x hx ↦ ht hAM (hCKA hx)
    have hCA : C ⊆ A := fun x hx ↦ hCKA ((hC x).mp hx)
    have hkC {t : ZFSet.{u}} (htk : t ∈ dom k) : apply k t ∈ C := (hC _).mpr ⟨t, htk, rfl⟩
    have hCfin : C.toSet.Finite := hCKfin.subset fun x hx ↦ (hC x).mp hx
    have hCanti : R.IsAntichain C := ⟨fun _ h ↦ ha.1 (hCA h), fun a h b h' ↦ ha.2 a (hCA h) b (hCA h')⟩
    have hCcount : IsCountableIn M.carrier C :=
      isCountableIn_of_isFiniteIn hCM (CohenSymmetry.finite_in hCM hCfin)
    have hCpred : IsPredenseBelow R C r := by
      intro w hw
      obtain ⟨w', hw'w, t, htk, hth⟩ := hkcomp w hw
      obtain ⟨a, haA, z, hz, hzw', hza⟩ := hpredA w' ((hw'w.trans hw).trans hr)
      have hak := hksound t htk w' (hw'w.trans hw) hth a haA ⟨z, hz, hzw', hza⟩
      exact ⟨a, by rw [hak]; exact hkC htk, z, hz, hzw'.trans hw'w, hza⟩
    -- select continuations with tables
    obtain ⟨f, hfM, hfun, hfrel⟩ := Singular.select_rel hCM hPP hrel fun a haC ↦
      (ZFSet.mem_sep.mp (hAA0 (hCA haC))).2
    have hspec : ∀ a ∈ C, a = restrict (apply f a) δ ∧
        FinTree.TreeIterLocal.Protected M hβ n E p (apply f a) ∧
        ∃ tab ∈ M.carrier, CTab M hβ (apply f a) (finZ E) tab D := fun a ha ↦
      hfrel a _ (pair_apply_mem (isFunction_of_isFunc hfun) (by rw [dom_eq_of_isFunc hfun]; exact ha))
    obtain ⟨q, hq, hres, hkE, hmix⟩ := FinTree.treeIter_mix M hδ hβ hδβ n E hE hp hr hCM hCcount hCanti
      hCpred hfM hfun (fun a h ↦ (hspec a h).1.symm) (fun a h ↦ (hspec a h).2.1.1)
      (fun a h ↦ (hspec a h).2.1.2)
    have hkeepξ : TreeIterKeep M hξ (zfNat.{u} n) q p := by
      have hdq := ((csIterPoset_le_iff S hβ).mp hq).2.2.1 hdξ
      have hrk' := hrk
      rw [← hres] at hrk'
      unfold FinTree.TreeIterKeep at hrk'
      rw [restrict_restrict_of_subset hξs,
        apply_restrict ((mem_csIterP S hβ).mp hq.mem_left).2.1 hdq hξδ,
        apply_restrict ((mem_csIterP S hβ).mp hp).2.1 hdξ hξδ] at hrk'
      exact hrk'
    choose! tabOf htabOf using fun a (ha : a ∈ C) ↦ (hspec a ha).2.2
    -- the combined table
    let KT : Set ZFSet.{u} := {x | ∃ t ∈ dom k, ∃ g e, ZFSet.pair g e ∈ tabOf (apply k t) ∧
      x = ZFSet.pair (insert (ZFSet.pair ξ t) g) e}
    have htabFin (t) (htk : t ∈ dom k) : (tabOf (apply k t)).toSet.Finite :=
      finite_of_isFunction (htabOf _ (hkC htk)).2.1.2.1 (htabOf _ (hkC htk)).2.1.2.2.1
    have hKTfin : KT.Finite := by
      refine (hkfin.biUnion fun t htk ↦ ((finite_pairs (htabFin t htk)).image
        fun ge : ZFSet.{u} × ZFSet.{u} ↦ ZFSet.pair (insert (ZFSet.pair ξ t) ge.1) ge.2)).subset ?_
      rintro _ ⟨t, htk, g, e, hge, rfl⟩
      exact Set.mem_biUnion htk ⟨(g, e), hge, rfl⟩
    have hKTM : KT ⊆ M.carrier := by
      rintro _ ⟨t, htk, g, e, hge, rfl⟩
      have htM := (htabOf _ (hkC htk)).1
      have htk' : t ∈ M.carrier := ht (dom_mem hkM) htk
      exact TransitiveModel.pair_mem (TransitiveModel.insert_mem
        (TransitiveModel.pair_mem hξM htk') (ht (dom_mem htM) (mem_dom.mpr ⟨e, hge⟩)))
        (ht (ran_mem htM) (mem_ran.mpr ⟨g, hge⟩))
    obtain ⟨tab, htabM, htab⟩ := PartitionForcing.finite_mem hKTfin hKTM
    have hkeysE (t) (htk : t ∈ dom k) {g : ZFSet.{u}} (hg : g ∈ dom (tabOf (apply k t))) :
        ZFSet.IsFunc (finZ E) (st pNorm.Full : ZFSet.{u}) g :=
      (htabOf _ (hkC htk)).2.1.2.2.2 g hg
    have hmemtab {x e : ZFSet.{u}} : ZFSet.pair x e ∈ tab ↔ ∃ t ∈ dom k, ∃ g,
        ZFSet.pair g e ∈ tabOf (apply k t) ∧ x = insert (ZFSet.pair ξ t) g := by
      rw [htab]
      constructor
      · rintro ⟨t, htk, g, e', hge, he⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
        exact ⟨t, htk, g, hge, rfl⟩
      · rintro ⟨t, htk, g, hge, rfl⟩
        exact ⟨t, htk, g, e, hge, rfl⟩
    have htabfun : IsFunction tab := by
      refine ⟨fun z hz ↦ ?_, fun x e₁ e₂ h₁ h₂ ↦ ?_⟩
      · obtain ⟨t, -, g, e, -, rfl⟩ := (htab z).mp hz
        exact ⟨_, _, rfl⟩
      · obtain ⟨t₁, ht₁, g₁, hg₁, rfl⟩ := hmemtab.mp h₁
        obtain ⟨t₂, ht₂, g₂, hg₂, he⟩ := hmemtab.mp h₂
        obtain ⟨rfl, rfl⟩ := insert_pair_inj (hkeysE t₁ ht₁ (mem_dom.mpr ⟨e₁, hg₁⟩)).1
          (hkeysE t₂ ht₂ (mem_dom.mpr ⟨e₂, hg₂⟩)).1 hξE he
        exact (htabOf _ (hkC ht₁)).2.1.2.1.2 _ _ _ hg₁ hg₂
    have hdomtab {x : ZFSet.{u}} : x ∈ dom tab ↔ ∃ t ∈ dom k, ∃ g ∈ dom (tabOf (apply k t)),
        x = insert (ZFSet.pair ξ t) g := by
      rw [mem_dom]
      constructor
      · rintro ⟨e, he⟩
        obtain ⟨t, htk, g, hge, rfl⟩ := hmemtab.mp he
        exact ⟨t, htk, g, mem_dom.mpr ⟨e, hge⟩, rfl⟩
      · rintro ⟨t, htk, g, hg, rfl⟩
        obtain ⟨e, he⟩ := mem_dom.mp hg
        exact ⟨e, hmemtab.mpr ⟨t, htk, g, he, rfl⟩⟩
    have hdomfin : (dom tab).toSet.Finite := by
      refine (hkfin.biUnion fun t htk ↦ ((htabOf _ (hkC htk)).2.1.2.2.1.image
        fun g ↦ insert (ZFSet.pair ξ t) g)).subset ?_
      intro x hx
      obtain ⟨t, htk, g, hg, rfl⟩ := hdomtab.mp hx
      exact Set.mem_biUnion htk ⟨g, hg, rfl⟩
    refine ⟨q, hq, fun η hη hηF ↦ ?_, tab, ⟨htabM, htabfun, hdomfin, fun x hx ↦ ?_⟩,
      fun x hx ↦ ?_, fun w hw hwq ↦ ?_, fun x hx e heD hxe w hw hwq hth ↦ ?_⟩
    · by_cases he : η = ξ
      · subst η; exact hkeepξ
      · exact hkE η hη (Finset.mem_erase.mpr ⟨he, hηF⟩)
    · -- the keys are tuples on `F`
      obtain ⟨t, htk, g, hg, rfl⟩ := hdomtab.mp hx
      rw [hFF]
      exact isFunc_insert_pair (hkeysE t htk hg) hξE (hkA t htk).1
    · -- entries in `D`
      obtain ⟨t, htk, g, hg, rfl⟩ := hdomtab.mp hx
      obtain ⟨e, heD, hge⟩ := (htabOf _ (hkC htk)).2.2.1 g hg
      exact ⟨e, heD, hmemtab.mpr ⟨t, htk, g, hge, rfl⟩⟩
    · -- completeness
      obtain ⟨a, haC, w₁, hw₁, hw₁w, hw₁a⟩ := hmix w hwq
      have hfa := (hspec a haC).1
      have hle₁ := csIter_le_restrict S hδ hβ (hw₁w.trans hwq)
      rw [hres] at hle₁
      obtain ⟨w₂', hw₂', t, htk, hth'⟩ := hkcomp _ hle₁
      have hle₁a := csIter_le_restrict S hδ hβ hw₁a
      rw [← hfa] at hle₁a
      have hak : a = apply k t := hksound t htk w₂' (hw₂'.trans hle₁) hth' a (hCA haC)
        (ForcingPoset.Compat.of_le (hw₂'.trans hle₁a))
      obtain ⟨hw₂, hres₂, hw₂₁, -⟩ := csIterConcat_props S hδ hβ hδβ hw₂'.mem_left hw₁ hw₂'
      have hth₂ : ThroughC M hξ (csIterConcat w₂' δ w₁) t :=
        (throughC_restrict hξ ((mem_csIterP S hβ).mp hw₂).2.1 hξδ hξs).mp (by rw [hres₂]; exact hth')
      have hw₂a : P.Le (csIterConcat w₂' δ w₁) (apply f (apply k t)) := by
        rw [← hak]; exact hw₂₁.trans hw₁a
      obtain ⟨w₃, hw₃, hw₃₂, g, hg, hthg⟩ :=
        (htabOf _ (hkC htk)).2.2.2.1 _ hw₂ hw₂a
      refine ⟨w₃, hw₃, hw₃₂.trans (hw₂₁.trans hw₁w), insert (ZFSet.pair ξ t) g,
        hdomtab.mpr ⟨t, htk, g, hg, rfl⟩, ?_⟩
      rw [hFF]
      intro η hη
      rcases ZFSet.mem_insert_iff.mp hη with he | hη
      · rw [he]
        have htω : t ∈ ZFSet.omega.{u} := st_subset _ (hkA t htk).1
        exact ⟨t, htω, ZFSet.mem_insert _ _, (pair_mem_throughSet M hβ).mpr
          ⟨⟨hw₃, hξβ, htω⟩, hξ, throughC_mono hβ hξ hw₃₂ hth₂⟩⟩
      · obtain ⟨t', ht', hηt', hTS'⟩ := hthg η hη
        exact ⟨t', ht', ZFSet.mem_insert_of_mem _ hηt', hTS'⟩
    · -- soundness
      obtain ⟨t, htk, g, hge, rfl⟩ := hmemtab.mp hxe
      have hgsub := (hkeysE t htk (mem_dom.mpr ⟨e, hge⟩)).1
      rw [hFF] at hth
      obtain ⟨t'', -, hξt'', hTSξ⟩ := hth ξ (ZFSet.mem_insert _ _)
      have ht'' := eq_of_pair_mem_insert hgsub hξE hξt''
      subst t''
      obtain ⟨-, hξ'', hthw⟩ := (pair_mem_throughSet M hβ).mp hTSξ
      obtain ⟨b, hbC, w₁, hw₁, hw₁w, hw₁b⟩ := hmix w hwq
      have hle₁ := csIter_le_restrict S hδ hβ (hw₁w.trans hwq)
      rw [hres] at hle₁
      have hle₁b := csIter_le_restrict S hδ hβ hw₁b
      rw [← (hspec b hbC).1] at hle₁b
      have hth₁ : ThroughC M hξ (restrict w₁ δ) t :=
        (throughC_restrict hξ ((mem_csIterP S hβ).mp hw₁).2.1 hξδ hξs).mpr
          (throughC_mono hβ hξ hw₁w hthw)
      have hbk : b = apply k t := hksound t htk _ hle₁ hth₁ b (hCA hbC)
        (ForcingPoset.Compat.of_le hle₁b)
      subst hbk
      have hthE : ThAll M hβ w₁ (finZ E) g := by
        intro η hη
        have hne : η ≠ ξ := fun h ↦ hξE (h ▸ hη)
        obtain ⟨t', ht', hηt', hTS'⟩ := thAll_mono hw₁w hth η (ZFSet.mem_insert_of_mem _ hη)
        exact ⟨t', ht', mem_of_pair_mem_insert hne hηt', hTS'⟩
      obtain ⟨z, hz, hzw₁, hze⟩ := (htabOf _ (hkC htk)).2.2.2.2 g (mem_dom.mpr ⟨e, hge⟩) e heD hge
        w₁ hw₁ hw₁b hthE
      exact ⟨z, hz, hzw₁.trans hw₁w, hze⟩

end Localize

end E1154.CTM.Iterand
