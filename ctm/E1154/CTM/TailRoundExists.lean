import E1154.CTM.TailLocalize
import E1154.CTM.TailActivate

/-!
# One round of the table-form fusion (WP2, for `TailGeneric`)

`exists_round` is the round requirement of WP3's `treeIter_fusion_rounds` (paper §5.3, steps 1–2
of the table form): below a condition `u` it activates the new coordinates, reads the first bits
of a name `τ` by a ground table on the branches at `Fnew`, and reads the low part of the tree at
each coordinate `ξ ∈ Fnew` by a ground table on the branches below `ξ`, keeping level `n` at the
old coordinates.

* Readings are kept under strengthening (`bitsRead_mono`, `treeRead_mono`), and so is the
  activation when the strengthening keeps level `≥ 4` (`activated_of_keep`).
* `readsBy_of_ctab`: a combinatorial table into a set of conditions each of which decides the
  value gives a reading table (`ctab_generic`).
* `exists_bits_step`, `exists_tree_step`: one reading, by `iter_keep_ctab` into the ground set of
  deciding conditions (definable by `definable_bitsRead`, `definable_treeRead` with an empty set of
  coordinates). The tree at `ξ` is read in `P_ξ` and the result is concatenated with the tail.
* `exists_round_inj`: activation (`exists_activate`, at heights above those already chosen, so
  that they are pairwise distinct), then the bits, then the trees in decreasing order of the
  coordinates, all keeping level `n + 4`; `exists_round` forgets the distinctness.

Reuse search (26 Dec 2026): topology-by-example has no reading tables; the keep and fusion
lemmas `IterLeAt.trans`, `iterLeAt_refl`, `CappedNorm.LeN.mono'`, `CappedNorm.norAt_congr`,
`csIterConcat_props`, `CSIter.concat_apply`, `Finset.exists_max_image`,
`ZFSet.IsOrdinal.mem_trichotomous` are used as they are.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

attribute [local instance] iterFinTree

/-! ### Keeping and activation -/

section Keep

variable {M : CTM.{u}}

/-- The value at `ξ` in the generic extension by `P_ξ` is a condition of the iterand. -/
theorem val_mem_iterP {β q η : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hη : η ∈ aleph2In M.carrier)
    (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P) (hd : η ∈ dom q) {G : Set ZFSet.{u}}
    (hG : IsGeneric (PreP M hη) G) (hg : restrict q η ∈ G) :
    val G (apply q η) ∈ (iterPoset (M.extend _ hG).carrier).P := by
  have hδ := FinTree.TreeIterLocal.succ_mem M hη
  have hηδ : η ∈ insert η η := ZFSet.mem_insert _ _
  have hηs : η ⊆ insert η η := fun _ h ↦ ZFSet.mem_insert_of_mem _ h
  have hqfun := ((mem_csIterP (iterSpec M) hβ).mp hq).2.1
  have hrP := (csIter_le_restrict (iterSpec M) hδ hβ (.refl hq)).mem_left
  have hdr : η ∈ dom (restrict q (insert η η)) := by
    rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hd, hηδ⟩
  have hgr : restrict (restrict q (insert η η)) η ∈ G := by
    rw [restrict_restrict_of_subset hηs]; exact hg
  have h := FinTree.TreeIterLocal.eval_last (hξ := hη) hG hrP hdr hgr
  rw [FinTreeIteration.eval M hη hG, apply_restrict hqfun hd hηδ] at h
  exact h

/-- An unchanged coordinate is kept at every level. -/
theorem keep_of_apply_eq {β q' q η : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hη : η ∈ aleph2In M.carrier)
    (h : (csIterPoset M (iterSpec M) hβ).Le q' q) (hd : η ∈ dom q)
    (he : apply q' η = apply q η) (m : ZFSet.{u}) : TreeIterKeep M hη m q' q := by
  intro G hG hg
  have hr := csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hη) hβ h
  rw [he]
  exact iterLeAt_refl (val_mem_iterP hβ hη h.mem_right hd hG (hG.upward hg hr.mem_right hr)) m

theorem keep_trans {β q₂ q₁ q₀ η m : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hη : η ∈ aleph2In M.carrier)
    (h : (csIterPoset M (iterSpec M) hβ).Le q₂ q₁) (h₂ : TreeIterKeep M hη m q₂ q₁)
    (h₁ : TreeIterKeep M hη m q₁ q₀) : TreeIterKeep M hη m q₂ q₀ := by
  intro G hG hg
  have hr := csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hη) hβ h
  exact IterLeAt.trans (h₂ G hG hg) (h₁ G hG (hG.upward hg hr.mem_right hr))

theorem keep_mono {q' q η : ZFSet.{u}} (hη : η ∈ aleph2In M.carrier) {m n : ℕ} (hnm : n ≤ m)
    (h : TreeIterKeep M hη (zfNat.{u} m) q' q) : TreeIterKeep M hη (zfNat.{u} n) q' q := by
  intro G hG hg
  have h' : IterLeAt (M.extend _ hG).carrier (zfNat.{u} m) (val G (apply q' η))
      (val G (apply q η)) := h G hG hg
  obtain ⟨hR, hT, hLe⟩ := h'
  show IterLeAt (M.extend _ hG).carrier (zfNat.{u} n) (val G (apply q' η)) (val G (apply q η))
  refine ⟨hR, hT, ?_⟩
  have em : de ℕ (zfNat.{u} m) = m := nt_zfNat m
  have en' : de ℕ (zfNat.{u} n) = n := nt_zfNat n
  rw [em] at hLe
  rw [en']
  exact hLe.mono' (rd_of_mem_iterP hT).2.1 hnm

theorem activated_of_apply_eq {β q' q ξ L : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hξ : ξ ∈ aleph2In M.carrier)
    (h : (csIterPoset M (iterSpec M) hβ).Le q' q) (he : apply q' ξ = apply q ξ)
    (ha : Activated M hξ L q) : Activated M hξ L q' := by
  obtain ⟨hL, hd, hst⟩ := ha
  refine ⟨hL, ((csIterPoset_le_iff (iterSpec M) hβ).mp h).2.2.1 hd, fun G hG hg ↦ ?_⟩
  have hr := csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hβ h
  rw [he]
  exact hst G hG (hG.upward hg hr.mem_right hr)

/-- Keeping level `m ≥ 4` keeps the activation: the stem below `L` and the norms `≥ 4` above. -/
theorem activated_of_keep {β q' q ξ L : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hξ : ξ ∈ aleph2In M.carrier)
    (h : (csIterPoset M (iterSpec M) hβ).Le q' q) {m : ℕ} (hm : 4 ≤ m)
    (hk : TreeIterKeep M hξ (zfNat.{u} m) q' q) (ha : Activated M hξ L q) :
    Activated M hξ L q' := by
  obtain ⟨hL, hd, hst⟩ := ha
  refine ⟨hL, ((csIterPoset_le_iff (iterSpec M) hβ).mp h).2.2.1 hd, fun G hG hg ↦ ?_⟩
  have hr := csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hβ h
  have hsT := hst G hG (hG.upward hg hr.mem_right hr)
  have hk' : IterLeAt (M.extend _ hG).carrier (zfNat.{u} m) (val G (apply q' ξ))
      (val G (apply q ξ)) := hk G hG hg
  obtain ⟨hR, hT, hLe⟩ := hk'
  obtain ⟨L', rfl⟩ := mem_omega_iff.mp hL
  obtain ⟨U, -, -, hU⟩ := mem_iterP.mp hR
  obtain ⟨T, -, -, hTe⟩ := mem_iterP.mp hT
  have em : de ℕ (zfNat.{u} m) = m := nt_zfNat m
  rw [hU, hTe, rd_st, rd_st, em] at hLe
  rw [hTe] at hsT
  rw [hU]
  have hs := (stemNormOn_st T L').mp hsT
  refine (stemNormOn_st U L').mpr ⟨fun s hs' t ht' ↦ hs.1 s (hLe.1 hs') t (hLe.1 ht'),
    fun s hsU hsL ↦ ?_⟩
  by_cases hks : pNorm.ell m T ≤ s.length
  · exact hm.trans (hLe.2.2 s hsU hks)
  · rw [CappedNorm.norAt_congr hLe.2.1 (by omega)]
    exact hs.2 s (hLe.1 hsU) hsL

end Keep

/-! ### Readings -/

section Readings

variable {M : CTM.{u}}

theorem bitsRead_mono {β τ n F q q' : ZFSet.{u}}
    {hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)}
    (h : (csIterPoset M (iterSpec M) hβ).Le q' q) (hb : BitsRead M hβ τ n F q) :
    BitsRead M hβ τ n F q' := by
  obtain ⟨tab, hIT, hall⟩ := hb
  exact ⟨tab, hIT, fun G hG hg ↦ hall G hG (hG.upward hg h.mem_right h)⟩

theorem treeRead_mono {β ξ h F q q' : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hξ : ξ ∈ aleph2In M.carrier)
    (hle : (csIterPoset M (iterSpec M) hβ).Le q' q) (he : apply q' ξ = apply q ξ)
    (ht : TreeRead M hξ h F q) : TreeRead M hξ h F q' := by
  obtain ⟨hF, tab, hIT, hall⟩ := ht
  have hr := csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hβ hle
  refine ⟨hF, tab, hIT, fun G hG hg ↦ ?_⟩
  rw [he]
  exact hall G hG (hG.upward hg hr.mem_right hr)

/-- A one-entry table on no coordinates. -/
theorem readsBy_single {P : ForcingPoset M.carrier} {c x : ZFSet.{u}} (hx : x ∈ M.carrier)
    {V : Set ZFSet.{u} → ZFSet.{u} → Prop} (hV : ∀ G, IsGeneric P G → c ∈ G → V G x) :
    ReadsBy M P c ∅ (insert (ZFSet.pair ∅ x) ∅) V := by
  have : TransitiveModel M.carrier := M.model
  have hmem : ZFSet.pair ∅ x ∈ (insert (ZFSet.pair ∅ x) ∅ : ZFSet.{u}) := ZFSet.mem_insert _ _
  have hdom {f : ZFSet.{u}} (hf : f ∈ dom (insert (ZFSet.pair ∅ x) ∅)) : f = ∅ := by
    obtain ⟨b, hb⟩ := mem_dom.mp hf
    rcases ZFSet.mem_insert_iff.mp hb with he | hb
    · exact (ZFSet.pair_inj.mp he).1
    · exact absurd hb (ZFSet.notMem_empty _)
  have hfun : IsFunction (insert (ZFSet.pair ∅ x) ∅ : ZFSet.{u}) := by
    refine ⟨fun z hz ↦ ?_, fun a y₁ y₂ h₁ h₂ ↦ ?_⟩
    · rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨_, _, rfl⟩
      · exact absurd hz (ZFSet.notMem_empty _)
    · rcases ZFSet.mem_insert_iff.mp h₁ with he₁ | h₁
      · rcases ZFSet.mem_insert_iff.mp h₂ with he₂ | h₂
        · exact (ZFSet.pair_inj.mp he₁).2.trans (ZFSet.pair_inj.mp he₂).2.symm
        · exact absurd h₂ (ZFSet.notMem_empty _)
      · exact absurd h₁ (ZFSet.notMem_empty _)
  have happ : apply (insert (ZFSet.pair ∅ x) ∅ : ZFSet.{u}) ∅ = x := apply_eq_of_mem hfun hmem
  refine ⟨⟨TransitiveModel.insert_mem (TransitiveModel.pair_mem (TransitiveModel.empty_mem _) hx)
      (TransitiveModel.empty_mem _), hfun,
      (Set.finite_singleton (∅ : ZFSet.{u})).subset fun f hf ↦ hdom hf, fun f hf ↦ ?_⟩,
    fun G hG hc ↦ ⟨⟨∅, mem_dom.mpr ⟨x, hmem⟩, fun η hη ↦ absurd hη (ZFSet.notMem_empty _)⟩,
      fun f hf _ ↦ ?_⟩⟩
  · rw [hdom hf]
    exact ⟨fun z hz ↦ absurd hz (ZFSet.notMem_empty _),
      fun z hz ↦ absurd hz (ZFSet.notMem_empty _)⟩
  · rw [hdom hf, happ]
    exact hV G hG hc

/-- A reading on no coordinates decides the value. -/
theorem exists_entry {P : ForcingPoset M.carrier} {c tab : ZFSet.{u}}
    {V : Set ZFSet.{u} → ZFSet.{u} → Prop} (hc : c ∈ P.P) (hr : ReadsBy M P c ∅ tab V) :
    ∃ x ∈ M.carrier, ∀ G, IsGeneric P G → c ∈ G → V G x := by
  have : TransitiveModel M.carrier := M.model
  obtain ⟨hIT, hall⟩ := hr
  obtain ⟨G, hG, hcG⟩ := exists_generic M P hc
  obtain ⟨f, hf, -⟩ := (hall G hG hcG).1
  refine ⟨apply tab f, M.model.trans (ran_mem hIT.1) (mem_ran.mpr ⟨f, pair_apply_mem hIT.2.1 hf⟩),
    fun H hH hcH ↦ (hall H hH hcH).2 f hf fun η hη ↦ absurd hη (ZFSet.notMem_empty _)⟩

/-- **Reading tables from combinatorial tables.** If every entry decides the value, a
combinatorial table at `c` gives a reading table at `c`. -/
theorem readsBy_of_ctab {γ : ZFSet.{u}}
    (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {c F tab D : ZFSet.{u}}
    (hctab : CTab M hγ c F tab D) (hFM : F ∈ M.carrier) {F₀ : Finset ZFSet.{u}}
    (hF₀ : F = finZ F₀) {V : Set ZFSet.{u} → ZFSet.{u} → Prop}
    (hD : ∀ e ∈ D, ∃ x ∈ M.carrier,
      ∀ G, IsGeneric (csIterPoset M (iterSpec M) hγ) G → e ∈ G → V G x) :
    ∃ tab', ReadsBy M (csIterPoset M (iterSpec M) hγ) c F tab' V := by
  classical
  have : TransitiveModel M.carrier := M.model
  have ht := M.model.trans
  obtain ⟨htabM, htabf, hdfin, hkeys⟩ := hctab.1
  have hent := hctab.2.1
  have hentD {f : ZFSet.{u}} (hf : f ∈ dom tab) : apply tab f ∈ D := by
    obtain ⟨e, heD, hfe⟩ := hent f hf
    rw [apply_eq_of_mem htabf hfe]; exact heD
  choose! xOf hxOfM hxOf using hD
  let K : Set ZFSet.{u} := (fun f ↦ ZFSet.pair f (xOf (apply tab f))) '' (dom tab).toSet
  have hKfin : K.Finite := hdfin.image _
  have hKM : K ⊆ M.carrier := by
    rintro _ ⟨f, hf, rfl⟩
    exact TransitiveModel.pair_mem (ht (dom_mem htabM) hf) (hxOfM _ (hentD hf))
  obtain ⟨tab', htab'M, htab'⟩ := PartitionForcing.finite_mem hKfin hKM
  have hmem' {f y : ZFSet.{u}} : ZFSet.pair f y ∈ tab' ↔ f ∈ dom tab ∧ y = xOf (apply tab f) := by
    rw [htab']
    constructor
    · rintro ⟨f', hf', he⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨hf', rfl⟩
    · rintro ⟨hf, rfl⟩
      exact ⟨f, hf, rfl⟩
  have hfun' : IsFunction tab' := by
    refine ⟨fun z hz ↦ ?_, fun a y₁ y₂ h₁ h₂ ↦ ?_⟩
    · obtain ⟨f, -, rfl⟩ := (htab' z).mp hz
      exact ⟨_, _, rfl⟩
    · rw [(hmem'.mp h₁).2, (hmem'.mp h₂).2]
  have hdom' {f : ZFSet.{u}} : f ∈ dom tab' ↔ f ∈ dom tab := by
    rw [mem_dom]
    constructor
    · rintro ⟨y, hy⟩
      exact (hmem'.mp hy).1
    · intro hf
      exact ⟨_, hmem'.mpr ⟨hf, rfl⟩⟩
  have happ' {f : ZFSet.{u}} (hf : f ∈ dom tab) : apply tab' f = xOf (apply tab f) :=
    apply_eq_of_mem hfun' (hmem'.mpr ⟨hf, rfl⟩)
  refine ⟨tab', ⟨htab'M, hfun', hdfin.subset fun f hf ↦ hdom'.mp hf,
    fun f hf ↦ hkeys f (hdom'.mp hf)⟩, fun G hG hc ↦ ?_⟩
  obtain ⟨⟨f, hf, hob⟩, hall⟩ := ctab_generic hctab hFM hF₀ hG hc
  refine ⟨⟨f, hdom'.mpr hf, hob⟩, fun f hf hob ↦ ?_⟩
  rw [happ' (hdom'.mp hf)]
  exact hxOf _ (hentD (hdom'.mp hf)) G hG (hall f (hdom'.mp hf) hob)

theorem heightLe_zfNat (k : ℕ) (s : List ℕ) :
    HeightLe (zfNat.{u} k) (en s : ZFSet.{u}) ↔ s ∈ pNorm.Full ∧ s.length ≤ k := by
  unfold HeightLe
  have he : (insert (zfNat.{u} k) (zfNat.{u} k) : ZFSet.{u}) = en (k + 1 : ℕ) := rfl
  rw [en_mem_st, he, mem_graph]
  exact and_congr_right fun _ ↦ by simp only [LongGe, not_le, Nat.lt_succ_iff]

end Readings

/-! ### One reading -/

section Steps

/-- **The bits step.** -/
theorem exists_bits_step (M : CTM.{u}) {β u₀ τ q₀ : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hτM : τ ∈ M.carrier)
    (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ)
    (hu : u₀ ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hbits : ∀ G, IsGeneric (csIterPoset M (iterSpec M) hβ) G → u₀ ∈ G →
      ∀ k ∈ ZFSet.omega.{u}, ∃ b ∈ zfNat.{u} 2, ZFSet.pair k b ∈ val G τ)
    (hq₀ : (csIterPoset M (iterSpec M) hβ).Le q₀ u₀) (k m : ℕ) (F : Finset ZFSet.{u})
    (hF : ∀ ξ ∈ F, ξ ∈ dom q₀) :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q q₀ ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ F → TreeIterKeep M hξ (zfNat.{u} m) q q₀) ∧
      BitsRead M hβ τ (zfNat.{u} k) (finZ F) q := by
  classical
  have : TransitiveModel M.carrier := M.model
  have ht := M.model.trans
  set P := csIterPoset M (iterSpec M) hβ with hPdef
  have h0M := TransitiveModel.empty_mem M.carrier
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hkM : zfNat.{u} k ∈ M.carrier := ht hω (zfNat_mem_omega k)
  have hDB : Definable1 M.carrier (fun d ↦ d ∈ P.P ∧ IsName P.P τ ∧
      BitsRead M hβ τ (zfNat.{u} k) ∅ d) :=
    ((((definable_bitsRead M hβ).spec hτM).spec hkM).spec h0M).of_iff fun _ _ ↦ Iff.rfl
  set D := ZFSet.sep (fun d ↦ d ∈ P.P ∧ IsName P.P τ ∧ BitsRead M hβ τ (zfNat.{u} k) ∅ d) P.P
    with hDdef
  have hDM : D ∈ M.carrier := sep_mem_of_definable hDB P.P_mem
  have hΦ : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ ∀ y ∈ ρ 1, y ∈ ρ 0) :=
    (PureDelta0.ball 1 (PureDelta0.mem 0 1)).of_iff fun _ ↦ Iff.rfl
  have hpred : IsPredenseBelow P D q₀ := by
    intro v hv
    obtain ⟨G, hG, hvG⟩ := exists_generic M P hv.mem_left
    have huG : u₀ ∈ G := hG.upward hvG hu (hv.trans hq₀)
    have hb := hbits G hG huG
    choose bOf hbOf2 hbOfτ using fun j : ℕ ↦ hb (zfNat.{u} j) (zfNat_mem_omega j)
    have h2M : zfNat.{u} 2 ∈ M.carrier := ht hω (zfNat_mem_omega 2)
    let K : Set ZFSet.{u} := Set.range fun j : Fin k ↦ ZFSet.pair (zfNat.{u} j.val) (bOf j.val)
    have hKM : K ⊆ M.carrier := by
      rintro _ ⟨j, rfl⟩
      exact TransitiveModel.pair_mem (ht hω (zfNat_mem_omega _)) (ht h2M (hbOf2 j.val))
    obtain ⟨w, hwM, hw⟩ := PartitionForcing.finite_mem (Set.finite_range _) hKM
    have hwfun : IsFunction w := by
      refine ⟨fun z hz ↦ ?_, fun a y₁ y₂ h₁ h₂ ↦ ?_⟩
      · obtain ⟨j, rfl⟩ := (hw z).mp hz
        exact ⟨_, _, rfl⟩
      · obtain ⟨j₁, he₁⟩ := (hw _).mp h₁
        obtain ⟨j₂, he₂⟩ := (hw _).mp h₂
        obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_inj.mp he₁
        obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_inj.mp he₂
        have hj : j₁.val = j₂.val := zfNat_injective (ha₁.trans ha₂.symm)
        rw [← hb₁, ← hb₂, hj]
    have hwτ : ∀ y ∈ w, y ∈ val G τ := by
      intro y hy
      obtain ⟨j, rfl⟩ := (hw y).mp hy
      exact hbOfτ j.val
    let ρ : ℕ → ZFSet.{u}
      | 0 => τ
      | _ => check ∅ w
    have hρ : ∀ i, ρ i ∈ M.carrier ∧ IsName P.P (ρ i) := by
      intro i
      rcases i with _ | i
      exacts [⟨hτM, hτ⟩, name_data M hβ hwM]
    have hval (H : Set ZFSet.{u}) (hH : IsGeneric P H) :
        (∀ y ∈ (val H ∘ ρ) 1, y ∈ (val H ∘ ρ) 0) ↔ ∀ y ∈ w, y ∈ val H τ := by
      have h0 : (∅ : ZFSet.{u}) ∈ H := hH.one_mem
      show (∀ y ∈ val H (check ∅ w), y ∈ val H τ) ↔ _
      rw [val_check h0]
    obtain ⟨s, hsG, hs⟩ := exists_forces_pure P hΦ (fun i ↦ (hρ i).1) (fun i ↦ (hρ i).2) hG
      ((hval G hG).mpr hwτ)
    obtain ⟨d, hdG, hds, hdv⟩ := hG.directed hsG hvG
    have hdP := hds.mem_left
    refine ⟨d, ZFSet.mem_sep.mpr ⟨hdP, hdP, hτ, insert (ZFSet.pair ∅ w) ∅,
      readsBy_single hwM fun H hH hdH ↦ ?_⟩, d, hdP, hdv, .refl hdP⟩
    have hsH : s ∈ H := hH.upward hdH (hG.subset hsG) hds
    have hsub := (hval H hH).mp (hs H hH hsH)
    intro k' hk'
    obtain ⟨j, rfl⟩ := mem_omega_iff.mp (isOrdinal_omega.isTransitive _ (zfNat_mem_omega k) hk')
    have hj : j < k := zfNat_mem_iff.mp hk'
    have hjw : ZFSet.pair (zfNat.{u} j) (bOf j) ∈ w := (hw _).mpr ⟨⟨j, hj⟩, rfl⟩
    rw [apply_eq_of_mem hwfun hjw]
    exact hsub _ hjw
  have hent : ∀ e ∈ D, ∃ x ∈ M.carrier, ∀ G, IsGeneric P G → e ∈ G →
      (fun G w ↦ ∀ k' ∈ zfNat.{u} k, ZFSet.pair k' (apply w k') ∈ val G τ) G x := by
    intro e he
    obtain ⟨heP, -, -, tab, hr⟩ := ZFSet.mem_sep.mp he
    exact exists_entry heP hr
  obtain ⟨q, hq, hkeep, tab, hct⟩ := iter_keep_ctab M hβ hq₀.mem_left m F hF hDM hpred
  have hFM : finZ F ∈ M.carrier :=
    finZ_mem fun x hx ↦ ht (dom_mem (ht P.P_mem hq₀.mem_left)) (hF x hx)
  obtain ⟨tab', hr'⟩ := readsBy_of_ctab hβ hct hFM rfl hent
  exact ⟨q, hq, hkeep, tab', hr'⟩

open Classical in
/-- **The tree step** at a coordinate `ξ`: the nodes of height `≤ k` of the tree at `ξ` are read
by a ground table on the branches at the coordinates of `F` below `ξ`; the coordinates outside
`ξ` are unchanged. -/
theorem exists_tree_step (M : CTM.{u}) {β q ξ : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P) (hξ : ξ ∈ aleph2In M.carrier)
    (hdξ : ξ ∈ dom q) (k m : ℕ) (F : Finset ZFSet.{u}) (hF : ∀ η ∈ F, η ∈ dom q) :
    ∃ q', (csIterPoset M (iterSpec M) hβ).Le q' q ∧
      (∀ η (hη : η ∈ aleph2In M.carrier), η ∈ F → TreeIterKeep M hη (zfNat.{u} m) q' q) ∧
      (∀ η ∈ dom q, η ∉ ξ → apply q' η = apply q η) ∧
      TreeRead M hξ (zfNat.{u} k) (finZ (F.filter (· ∈ ξ))) q' := by
  have : TransitiveModel M.carrier := M.model
  have ht := M.model.trans
  let S := iterSpec M
  set P := csIterPoset M S hβ with hPdef
  have hξ' : ξ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) := ZFSet.mem_insert_of_mem _ hξ
  set R := csIterPoset M S hξ' with hRdef
  have hqP := (mem_csIterP S hβ).mp hq
  obtain ⟨hc, hσM, hσN, hξsβ, hξβ⟩ := coord_data M hβ hξ hq hdξ
  set σ := apply q ξ with hσdef
  have hqM : q ∈ M.carrier := ht P.P_mem hq
  have hξM : ξ ∈ M.carrier := ht (dom_mem hqM) hdξ
  have h0M := TransitiveModel.empty_mem M.carrier
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hkM : zfNat.{u} k ∈ M.carrier := ht hω (zfNat_mem_omega k)
  have hrq : restrict q ξ ∈ M.carrier := ht R.P_mem hc
  have hpairM : ZFSet.pair ξ σ ∈ M.carrier := TransitiveModel.pair_mem hξM hσM
  have hTR : Definable1 M.carrier (fun c ↦ c ∈ P.P ∧ ξ ∈ dom c ∧
      ∃ hξ : ξ ∈ aleph2In M.carrier, TreeRead M hξ (zfNat.{u} k) ∅ c) :=
    ((((definable_treeRead M hβ).spec hξM).spec hkM).spec h0M).of_iff fun _ _ ↦ Iff.rfl
  have hRP : R.P ∈ M.carrier := R.P_mem
  have hPP : P.P ∈ M.carrier := P.P_mem
  have hDp : Definable1 M.carrier (fun d ↦ R.Le d (restrict q ξ) ∧ ∃ c ∈ M.carrier,
      restrict c ξ = d ∧ ZFSet.pair ξ σ ∈ c ∧ (c ∈ P.P ∧ ξ ∈ dom c ∧
        ∃ hξ : ξ ∈ aleph2In M.carrier, TreeRead M hξ (zfNat.{u} k) ∅ c)) := by
    zfdef [definable_le R, hTR]
  set D := ZFSet.sep (fun d ↦ R.Le d (restrict q ξ) ∧ ∃ c ∈ M.carrier,
      restrict c ξ = d ∧ ZFSet.pair ξ σ ∈ c ∧ (c ∈ P.P ∧ ξ ∈ dom c ∧
        ∃ hξ : ξ ∈ aleph2In M.carrier, TreeRead M hξ (zfNat.{u} k) ∅ c)) R.P with hDdef
  have hDM : D ∈ M.carrier := sep_mem_of_definable hDp hRP
  -- the bounded statement read at the deciding conditions
  have hΦ : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
      (∀ y ∈ ρ 0, y ∈ ρ 2 → ZFSet.pair (ρ 3) y ∉ ρ 4 → y ∈ ρ 1) ∧ ∀ y ∈ ρ 1, y ∈ ρ 0) :=
    ((PureDelta0.ball 0 ((PureDelta0.mem 0 3).imp ((PureDelta0.pair_mem 4 0 5).not.imp
      (PureDelta0.mem 0 2)))).and (PureDelta0.ball 1 (PureDelta0.mem 0 1))).of_iff
      fun _ ↦ Iff.rfl
  have hpred : IsPredenseBelow R D (restrict q ξ) := by
    intro v hv
    obtain ⟨H, hH, hvH⟩ := exists_generic M R hv.mem_left
    let Y : Set ZFSet.{u} := {y | y ∈ val H σ ∧ HeightLe (zfNat.{u} k) y}
    have hYfin : Y.Finite := by
      refine (((Finset.range (k + 1)).biUnion fun ℓ ↦ pNorm.level ℓ).finite_toSet.image
        (fun s ↦ (en s : ZFSet.{u}))).subset ?_
      rintro y ⟨-, hyh⟩
      obtain ⟨s, -, rfl⟩ := mem_st.mp hyh.1
      obtain ⟨hsF, hsk⟩ := (heightLe_zfNat k s).mp hyh
      exact ⟨s, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s.length,
        Finset.mem_range.mpr (by omega), CappedNorm.mem_level.mpr ⟨hsF, rfl⟩⟩), rfl⟩
    have hYM : Y ⊆ M.carrier := fun y hy ↦ ht hω (st_subset _ hy.2.1)
    obtain ⟨x, hxM, hx⟩ := PartitionForcing.finite_mem hYfin hYM
    let ρ : ℕ → ZFSet.{u}
      | 0 => σ
      | 1 => check ∅ x
      | 2 => check ∅ (st pNorm.Full)
      | 3 => check ∅ (insert (zfNat.{u} k) (zfNat.{u} k))
      | _ => check ∅ (graph LongGe)
    have hρ : ∀ i, ρ i ∈ M.carrier ∧ IsName R.P (ρ i) := by
      intro i
      rcases i with _ | _ | _ | _ | i
      exacts [⟨hσM, hσN⟩, name_data M hξ' hxM, name_data M hξ' (iPar_mem 4),
        name_data M hξ' (TransitiveModel.insert_mem hkM hkM), name_data M hξ' (iPar_mem 7)]
    have hval (H' : Set ZFSet.{u}) (hH' : IsGeneric R H') :
        ((∀ y ∈ (val H' ∘ ρ) 0, y ∈ (val H' ∘ ρ) 2 → ZFSet.pair ((val H' ∘ ρ) 3) y ∉
            (val H' ∘ ρ) 4 → y ∈ (val H' ∘ ρ) 1) ∧ ∀ y ∈ (val H' ∘ ρ) 1, y ∈ (val H' ∘ ρ) 0) ↔
          ((∀ y ∈ val H' σ, y ∈ (st pNorm.Full : ZFSet.{u}) →
              ZFSet.pair (insert (zfNat.{u} k) (zfNat.{u} k)) y ∉ (graph LongGe : ZFSet.{u}) →
                y ∈ x) ∧ ∀ y ∈ x, y ∈ val H' σ) := by
      have h0 : (∅ : ZFSet.{u}) ∈ H' := hH'.one_mem
      show ((∀ y ∈ val H' σ, y ∈ val H' (check ∅ (st pNorm.Full)) →
          ZFSet.pair (val H' (check ∅ (insert (zfNat.{u} k) (zfNat.{u} k)))) y ∉
            val H' (check ∅ (graph LongGe)) → y ∈ val H' (check ∅ x)) ∧
          ∀ y ∈ val H' (check ∅ x), y ∈ val H' σ) ↔ _
      rw [val_check h0, val_check h0, val_check h0, val_check h0]
    have hholds : (∀ y ∈ val H σ, y ∈ (st pNorm.Full : ZFSet.{u}) →
        ZFSet.pair (insert (zfNat.{u} k) (zfNat.{u} k)) y ∉ (graph LongGe : ZFSet.{u}) → y ∈ x) ∧
        ∀ y ∈ x, y ∈ val H σ :=
      ⟨fun y hy hyF hyn ↦ (hx y).mpr ⟨hy, hyF, hyn⟩, fun y hy ↦ ((hx y).mp hy).1⟩
    obtain ⟨s, hsH, hs⟩ := exists_forces_pure R hΦ (fun i ↦ (hρ i).1) (fun i ↦ (hρ i).2) hH
      ((hval H hH).mpr hholds)
    obtain ⟨d, hdH, hds, hdv⟩ := hH.directed hsH hvH
    have hdR := hds.mem_left
    have hdq : R.Le d (restrict q ξ) := hdv.trans hv
    obtain ⟨hcP, hcres, hcq, -⟩ := csIterConcat_props S hξ' hβ hξsβ hdR hq hdq
    have hcfun := ((mem_csIterP S hβ).mp hcP).2.1
    have hdc : ξ ∈ dom (csIterConcat d ξ q) :=
      ((csIterPoset_le_iff S hβ).mp hcq).2.2.1 hdξ
    have happ : apply (csIterConcat d ξ q) ξ = σ :=
      CSIter.concat_apply hqP.2.1 hcfun hdξ (ZFSet.mem_irrefl ξ)
    have hpc : ZFSet.pair ξ σ ∈ csIterConcat d ξ q := by
      have h := pair_apply_mem hcfun hdc
      rwa [happ] at h
    have hTRc : TreeRead M hξ (zfNat.{u} k) ∅ (csIterConcat d ξ q) := by
      refine ⟨ZFSet.empty_subset _, insert (ZFSet.pair ∅ x) ∅, ?_⟩
      rw [hcres, happ]
      refine readsBy_single hxM fun H' hH' hdH' ↦ ?_
      have hsH' : s ∈ H' := hH'.upward hdH' (hH.subset hsH) hds
      obtain ⟨h1, h2⟩ := (hval H' hH').mp (hs H' hH' hsH')
      intro y hy
      exact ⟨fun hyσ ↦ h1 y hyσ hy.1 hy.2, fun hyx ↦ h2 y hyx⟩
    exact ⟨d, ZFSet.mem_sep.mpr ⟨hdR, hdq, _, ht hPP hcP, hcres, hpc, hcP, hdc, hξ, hTRc⟩,
      d, hdR, hdv, .refl hdR⟩
  have hent : ∀ e ∈ D, ∃ x ∈ M.carrier, ∀ G, IsGeneric R G → e ∈ G →
      (fun G x ↦ ∀ y, HeightLe (zfNat.{u} k) y → (y ∈ val G σ ↔ y ∈ x)) G x := by
    intro e he
    obtain ⟨heR, -, c, -, hce, hpc, hcP, -, hξc, -, tab, hr⟩ := ZFSet.mem_sep.mp he
    have hcfun := ((mem_csIterP S hβ).mp hcP).2.1
    have happ : apply c ξ = σ := apply_eq_of_mem hcfun hpc
    rw [hce, happ] at hr
    exact exists_entry heR hr
  have hFξ : ∀ η ∈ F.filter (· ∈ ξ), η ∈ dom (restrict q ξ) := by
    intro η hη
    obtain ⟨hηF, hηξ⟩ := Finset.mem_filter.mp hη
    rw [dom_restrict]
    exact ZFSet.mem_inter.mpr ⟨hF η hηF, hηξ⟩
  obtain ⟨q'', hq'', hkeep'', tab, hct⟩ :=
    iter_keep_ctab M hξ' hc m (F.filter (· ∈ ξ)) hFξ hDM hpred
  have hFM : finZ (F.filter (· ∈ ξ)) ∈ M.carrier :=
    finZ_mem fun x hx ↦ ht (dom_mem hqM) (hF x (Finset.mem_filter.mp hx).1)
  obtain ⟨tab', hr'⟩ := readsBy_of_ctab hξ' hct hFM rfl hent
  obtain ⟨hq'P, hq'res, hq'q, -⟩ := csIterConcat_props S hξ' hβ hξsβ hq''.mem_left hq hq''
  have hq'fun := ((mem_csIterP S hβ).mp hq'P).2.1
  have hdom' : dom q ⊆ dom (csIterConcat q'' ξ q) := ((csIterPoset_le_iff S hβ).mp hq'q).2.2.1
  have happ' : ∀ η ∈ dom q, η ∉ ξ → apply (csIterConcat q'' ξ q) η = apply q η :=
    fun η hη hηξ ↦ CSIter.concat_apply hqP.2.1 hq'fun hη hηξ
  refine ⟨csIterConcat q'' ξ q, hq'q, fun η hη hηF ↦ ?_, happ', ?_⟩
  · by_cases hηξ : η ∈ ξ
    · have hηs : η ⊆ ξ := (csIter_isOrdinal S hξ').isTransitive _ hηξ
      have hdη := hF η hηF
      have e1 : restrict (csIterConcat q'' ξ q) η = restrict q'' η := by
        rw [← restrict_restrict_of_subset hηs, hq'res]
      have e2 : apply (csIterConcat q'' ξ q) η = apply q'' η := by
        rw [← apply_restrict hq'fun (hdom' hdη) hηξ, hq'res]
      have e3 : apply (restrict q ξ) η = apply q η := apply_restrict hqP.2.1 hdη hηξ
      have hk := hkeep'' η hη (Finset.mem_filter.mpr ⟨hηF, hηξ⟩)
      intro G hG hg
      rw [e2, ← e3]
      exact hk G hG (by rw [← e1]; exact hg)
    · exact keep_of_apply_eq hβ hη hq'q (hF η hηF) (happ' η (hF η hηF) hηξ) _
  · have happξ : apply (csIterConcat q'' ξ q) ξ = σ := happ' ξ hdξ (ZFSet.mem_irrefl ξ)
    refine ⟨fun x hx ↦ (Finset.mem_filter.mp (mem_finZ.mp hx)).2, tab', ?_⟩
    rw [hq'res, happξ]
    exact hr'

end Steps

/-! ### The round -/

open Classical in
/-- **One round of the table-form fusion** (paper §5.3, steps 1–2), with distinct activation
heights: below `u`, keeping level `n` at the old coordinates, the new coordinates are activated at
pairwise distinct heights `Lf ξ ≥ lam`, the first `n + 1` bits of `τ` are read by a ground table on
the branches at `Fnew`, and the nodes of height `≤ n + 1` of the tree at each `ξ ∈ Fnew` are read by
a ground table on the branches at the coordinates of `Fnew` below `ξ`. -/
theorem exists_round_inj (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {τ : ZFSet.{u}}
    (hτM : τ ∈ M.carrier) (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ) {u₀ : ZFSet.{u}}
    (hu : u₀ ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hbits : ∀ G, IsGeneric (csIterPoset M (iterSpec M) hβ) G → u₀ ∈ G →
      ∀ k ∈ ZFSet.omega.{u}, ∃ b ∈ zfNat.{u} 2, ZFSet.pair k b ∈ val G τ)
    (n : ℕ) (Fold Fnew : Finset ZFSet.{u}) (hsub : Fold ⊆ Fnew)
    (hdom : ∀ ξ ∈ Fnew, ξ ∈ dom u₀) (lam : ℕ) :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q u₀ ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ Fold → TreeIterKeep M hξ (zfNat.{u} n) q u₀) ∧
      BitsRead M hβ τ (zfNat.{u} (n + 1)) (finZ Fnew) q ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ Fnew →
        TreeRead M hξ (zfNat.{u} (n + 1)) (finZ (Fnew.filter (· ∈ ξ))) q) ∧
      ∃ Lf : ZFSet.{u} → ℕ, (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ Fnew → ξ ∉ Fold →
          lam ≤ Lf ξ ∧ Activated M hξ (zfNat.{u} (Lf ξ)) q) ∧
        Set.InjOn Lf {ξ | ξ ∈ Fnew ∧ ξ ∉ Fold} := by
  have : TransitiveModel M.carrier := M.model
  set m := n + 4 with hm
  let S := iterSpec M
  set P := csIterPoset M S hβ with hPdef
  have hdomLe {q q' : ZFSet.{u}} (h : P.Le q' q) : dom q ⊆ dom q' :=
    ((csIterPoset_le_iff S hβ).mp h).2.2.1
  -- activation of the new coordinates
  have hact : ∀ A : Finset ZFSet.{u}, A ⊆ Fnew → (∀ ξ ∈ A, ξ ∉ Fold) → ∃ q₁, P.Le q₁ u₀ ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ Fold → TreeIterKeep M hξ (zfNat.{u} m) q₁ u₀) ∧
      ∃ Lf : ZFSet.{u} → ℕ, (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ A →
        lam ≤ Lf ξ ∧ Activated M hξ (zfNat.{u} (Lf ξ)) q₁) ∧ Set.InjOn Lf (A : Set ZFSet.{u}) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact fun _ _ ↦ ⟨u₀, .refl hu, fun ξ hξ hξF ↦
        keep_of_apply_eq hβ hξ (.refl hu) (hdom ξ (hsub hξF)) rfl _, fun _ ↦ lam, by simp,
        fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
    | @insert ξ A hξA ih =>
      intro hA hAo
      obtain ⟨q₁, hq₁, hk₁, Lf₁, ha₁, hinj₁⟩ := ih (fun x hx ↦ hA (Finset.mem_insert_of_mem hx))
        fun x hx ↦ hAo x (Finset.mem_insert_of_mem hx)
      have hdom₁ : ∀ η ∈ Fnew, η ∈ dom q₁ := fun η hη ↦ hdomLe hq₁ (hdom η hη)
      have hξN : ξ ∈ Fnew := hA (Finset.mem_insert_self _ _)
      have hξβ : ξ ∈ β := ((mem_csIterP S hβ).mp hq₁.mem_left).2.2.1 (hdom₁ ξ hξN)
      have hξ := csIter_subset_kappa S hβ hξβ
      have hFA : ∀ η ∈ Fold ∪ A, η ∈ dom q₁ := by
        intro η hη
        rcases Finset.mem_union.mp hη with h | h
        · exact hdom₁ η (hsub h)
        · exact hdom₁ η (hA (Finset.mem_insert_of_mem h))
      have hξFA : ξ ∉ Fold ∪ A := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact hAo ξ (Finset.mem_insert_self _ _) h
        · exact hξA h
      -- the new height lies above all heights chosen so far
      obtain ⟨q₂, hq₂, hk₂, L, hL, hact₂⟩ :=
        exists_activate M hβ hq₁.mem_left hξ (hdom₁ ξ hξN) m (Fold ∪ A) hFA hξFA
          (lam + A.sup Lf₁ + 1)
      have hbig : ∀ η ∈ A, Lf₁ η < L := fun η hη ↦ by
        have := Finset.le_sup (f := Lf₁) hη
        omega
      let Lf : ZFSet.{u} → ℕ := fun η ↦ if η = ξ then L else Lf₁ η
      have hLfξ : Lf ξ = L := if_pos rfl
      have hLfη (η : ZFSet.{u}) (h : η ≠ ξ) : Lf η = Lf₁ η := if_neg h
      refine ⟨q₂, hq₂.trans hq₁, fun η hη hηF ↦
        keep_trans hβ hη hq₂ (hk₂ η hη (Finset.mem_union_left _ hηF)) (hk₁ η hη hηF),
        Lf, fun η hη hηA ↦ ?_, fun a ha b hb hab ↦ ?_⟩
      · by_cases he : η = ξ
        · subst η
          rw [hLfξ]
          exact ⟨by omega, hact₂⟩
        · have hηA' := (Finset.mem_insert.mp hηA).resolve_left he
          obtain ⟨hL', ha'⟩ := ha₁ η hη hηA'
          rw [hLfη η he]
          exact ⟨hL', activated_of_keep hβ hη hq₂ (by omega)
            (hk₂ η hη (Finset.mem_union_right _ hηA')) ha'⟩
      · have ha' := Finset.mem_insert.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_insert.mp (Finset.mem_coe.mp hb)
        by_cases hae : a = ξ <;> by_cases hbe : b = ξ
        · rw [hae, hbe]
        · rw [hae, hLfξ, hLfη b hbe] at hab
          have := hbig b (hb'.resolve_left hbe)
          exact absurd hab (by omega)
        · rw [hbe, hLfξ, hLfη a hae] at hab
          have := hbig a (ha'.resolve_left hae)
          exact absurd hab (by omega)
        · rw [hLfη a hae, hLfη b hbe] at hab
          exact hinj₁ (Finset.mem_coe.mpr (ha'.resolve_left hae))
            (Finset.mem_coe.mpr (hb'.resolve_left hbe)) hab
  obtain ⟨q₁, hq₁, hk₁, Lf, ha₁, hinj⟩ := hact (Fnew.filter (· ∉ Fold)) (Finset.filter_subset _ _)
    fun ξ hξ ↦ (Finset.mem_filter.mp hξ).2
  have hdom₁ : ∀ η ∈ Fnew, η ∈ dom q₁ := fun η hη ↦ hdomLe hq₁ (hdom η hη)
  -- the bits
  obtain ⟨q₂, hq₂, hk₂, hb₂⟩ :=
    exists_bits_step M hβ hτM hτ hu hbits hq₁ (n + 1) m Fnew hdom₁
  have hdom₂ : ∀ η ∈ Fnew, η ∈ dom q₂ := fun η hη ↦ hdomLe hq₂ (hdom₁ η hη)
  -- the trees, from the largest coordinate down
  have htrees : ∀ A : Finset ZFSet.{u}, A ⊆ Fnew → ∀ q, q ∈ P.P → (∀ η ∈ Fnew, η ∈ dom q) →
      ∃ q', P.Le q' q ∧
        (∀ η (hη : η ∈ aleph2In M.carrier), η ∈ Fnew → TreeIterKeep M hη (zfNat.{u} m) q' q) ∧
        (∀ η ∈ dom q, (∀ ζ ∈ A, η ∉ ζ) → apply q' η = apply q η) ∧
        ∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ A →
          TreeRead M hξ (zfNat.{u} (n + 1)) (finZ (Fnew.filter (· ∈ ξ))) q' := by
    intro A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      intro hA q hq hdq
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact ⟨q, .refl hq, fun η hη hηN ↦ keep_of_apply_eq hβ hη (.refl hq) (hdq η hηN) rfl _,
          fun _ _ _ ↦ rfl, by simp⟩
      obtain ⟨ξ, hξA, hmax⟩ := Finset.exists_max_image A ZFSet.rank hne
      have hξN := hA hξA
      have hdξ := hdq ξ hξN
      have hξβ : ξ ∈ β := ((mem_csIterP S hβ).mp hq).2.2.1 hdξ
      have hξ := csIter_subset_kappa S hβ hξβ
      obtain ⟨q₁', hq₁', hk₁', happ₁, htr₁⟩ :=
        exists_tree_step M hβ hq hξ hdξ (n + 1) m Fnew hdq
      have hdq₁ : ∀ η ∈ Fnew, η ∈ dom q₁' := fun η hη ↦ hdomLe hq₁' (hdq η hη)
      obtain ⟨q', hq', hk', happ', htr'⟩ := ih (A.erase ξ) (Finset.erase_ssubset hξA)
        (fun x hx ↦ hA (Finset.mem_of_mem_erase hx)) q₁' hq₁'.mem_left hdq₁
      have hbelow : ∀ ζ ∈ A.erase ξ, ζ ∈ ξ := by
        intro ζ hζ
        obtain ⟨hne, hζA⟩ := Finset.mem_erase.mp hζ
        have hζβ : ζ ∈ β := ((mem_csIterP S hβ).mp hq).2.2.1 (hdq ζ (hA hζA))
        rcases ZFSet.IsOrdinal.mem_trichotomous ((csIter_isOrdinal S hβ).mem hζβ)
          ((csIter_isOrdinal S hβ).mem hξβ) with h | h | h
        · exact h
        · exact absurd h hne
        · exact absurd (hmax ζ hζA) (not_le.mpr (ZFSet.rank_lt_of_mem h))
      refine ⟨q', hq'.trans hq₁', fun η hη hηN ↦ keep_trans hβ hη hq' (hk' η hη hηN)
        (hk₁' η hη hηN), fun η hηd hηA ↦ ?_, fun ζ hζ hζA ↦ ?_⟩
      · rw [happ' η (hdomLe hq₁' hηd) fun ζ hζ ↦ hηA ζ (Finset.mem_of_mem_erase hζ),
          happ₁ η hηd (hηA ξ hξA)]
      · by_cases hζξ : ζ = ξ
        · subst ζ
          exact treeRead_mono hβ hζ hq'
            (happ' ξ (hdq₁ ξ hξN) fun ζ' hζ' h ↦ ZFSet.mem_asymm (hbelow ζ' hζ') h) htr₁
        · exact htr' ζ hζ (Finset.mem_erase.mpr ⟨hζξ, hζA⟩)
  obtain ⟨q₃, hq₃, hk₃, -, htr₃⟩ := htrees Fnew subset_rfl q₂ hq₂.mem_left hdom₂
  refine ⟨q₃, hq₃.trans (hq₂.trans hq₁), fun ξ hξ hξF ↦ ?_, bitsRead_mono hq₃ hb₂, htr₃,
    Lf, fun ξ hξ hξN hξF ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · exact keep_mono hξ (by omega) (keep_trans hβ hξ hq₃ (hk₃ ξ hξ (hsub hξF))
      (keep_trans hβ hξ hq₂ (hk₂ ξ hξ (hsub hξF)) (hk₁ ξ hξ hξF)))
  · obtain ⟨hL, ha⟩ := ha₁ ξ hξ (Finset.mem_filter.mpr ⟨hξN, hξF⟩)
    exact ⟨hL, activated_of_keep hβ hξ hq₃ (by omega) (hk₃ ξ hξ hξN)
      (activated_of_keep hβ hξ hq₂ (by omega) (hk₂ ξ hξ hξN) ha)⟩
  · exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ha))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr hb)) hab

open Classical in
/-- **One round of the table-form fusion** (paper §5.3, steps 1–2), with one activation height for
each new coordinate (`exists_round_inj` also makes them pairwise distinct). -/
theorem exists_round (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {τ : ZFSet.{u}}
    (hτM : τ ∈ M.carrier) (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ) {u₀ : ZFSet.{u}}
    (hu : u₀ ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hbits : ∀ G, IsGeneric (csIterPoset M (iterSpec M) hβ) G → u₀ ∈ G →
      ∀ k ∈ ZFSet.omega.{u}, ∃ b ∈ zfNat.{u} 2, ZFSet.pair k b ∈ val G τ)
    (n : ℕ) (Fold Fnew : Finset ZFSet.{u}) (hsub : Fold ⊆ Fnew)
    (hdom : ∀ ξ ∈ Fnew, ξ ∈ dom u₀) (lam : ℕ) :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q u₀ ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ Fold → TreeIterKeep M hξ (zfNat.{u} n) q u₀) ∧
      BitsRead M hβ τ (zfNat.{u} (n + 1)) (finZ Fnew) q ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ Fnew →
        TreeRead M hξ (zfNat.{u} (n + 1)) (finZ (Fnew.filter (· ∈ ξ))) q) ∧
      ∀ ξ (hξ : ξ ∈ aleph2In M.carrier), ξ ∈ Fnew → ξ ∉ Fold →
        ∃ L : ℕ, lam ≤ L ∧ Activated M hξ (zfNat.{u} L) q := by
  obtain ⟨q, h₁, h₂, h₃, h₄, Lf, hLf, -⟩ :=
    exists_round_inj M hβ hτM hτ hu hbits n Fold Fnew hsub hdom lam
  exact ⟨q, h₁, h₂, h₃, h₄, fun ξ hξ hN hO ↦ ⟨Lf ξ, (hLf ξ hξ hN hO).1, (hLf ξ hξ hN hO).2⟩⟩

end E1154.CTM.Iterand
