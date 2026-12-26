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

end E1154.CTM.Iterand
