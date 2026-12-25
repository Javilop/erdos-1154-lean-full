import E1154.CTM.IterandProper

/-!
# Lemma `one` inside a model: finite readings for one iterand (WP2, first step of `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.1, Lemma `one`): if `T` forces a name into a
ground set, there is `U ≤ₙ T` on which the value is read by a finite table on a finite prefix of
the generic branch. Here this is proved for the tree forcing `iterPoset N` of any transitive model
`N`, in the form used by Lemma `iteration`, with dense sets in place of names:

* `exists_front_in`: for a dense open set `E ∈ N` of conditions, every `p` and every `n`, there
  are `q ≤ₙ p` and finitely many conditions `V w ∈ E` below `q` such that every generic filter
  through `q` contains one of them;
* `exists_reading` (Lemma `one`): over a countable transitive model, if `p` forces a name `τ`
  into a ground set `a`, there are `q ≤ₙ p`, finitely many conditions `V w` below `q` and values
  `b w ∈ a` with `V w ⊩ τ = b w`, one of the `V w` in every generic filter through `q`. The
  `b w` are the finite table.

The combinatorial core is `CappedNorm.exists_front` (`IterandTree`); here its hypotheses are
discharged inside `N`, as in the antichain clause of `IterandProper.iterPoset_isAxiomA`.

## Search record (25 Dec 2026)

Reused: `CappedNorm.exists_front`, `IsCond.cone`, `cone_subset`, `mem_of_subset_cone`
(`IterandTree`); `def_isCond`, `def_normGe`, `sterm_cone`, `def_st_mem`, `def_marked`,
`real_cone`, `real_union`, `real_empty`, `exists_isFiniteIn`, `of_st_mem_iterP`, `ASet`
(`IterandProper`); topology-by-example's `IsGeneric`, `exists_generic`, `truth_eq`,
`ForcesEq.mono`, `definable3_forcesEq`, `check`, `check_mem`, `definable2_check`, `val_check`,
`isName_check`, `sep_mem_of_definable`, and the `rdef`/`zfdef` calculi. No reading
lemma for a tree forcing inside a transitive model exists in topology-by-example@bc1c08a
(its Sacks and Miller fusion readings are for their own posets) or in Mathlib.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller ProperIteration

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- The predicate `Init` of the front construction for the family `ASet E`, with quantifiers over
reals only. -/
def InitIn (N : Set ZFSet.{u}) [TransitiveModel N] (E : ZFSet.{u}) (p : Set (List ℕ)) (n : ℕ)
    (w : List ℕ) : Prop :=
  ∃ V : Set (List ℕ), Real N V ∧ st V ∈ E ∧ pNorm.IsCond V ∧ V ⊆ p ∧
    V ⊆ CappedNorm.cone V w ∧ w ∈ V ∧ pNorm.NormGe V n w.length

theorem initIn_iff {E : ZFSet.{u}} {p : Set (List ℕ)} {n : ℕ} {w : List ℕ} :
    pNorm.Init {T | Real N T} (ASet E) p n w ↔ InitIn N E p n w := Iff.rfl

/-- `Init` for the family `ASet E` is definable. -/
theorem def_initIn {E : ZFSet.{u}} (hE : E ∈ N) (hEω : ∀ y ∈ E, y ⊆ ZFSet.omega)
    {p : Set (List ℕ)} (hp : Real N p) {n : ℕ} {w : (ℕ → ZFSet.{u}) → List ℕ} (hw : Term N w) :
    DefinablePred N (fun ρ ↦ pNorm.Init {T | Real N T} (ASet E) p n (w ρ)) := by
  have h : DefinablePred N (fun ρ ↦ InitIn N E p n (w ρ)) := by
    unfold InitIn
    rdef [def_isCond, def_normGe, sterm_cone, def_st_mem hE hEω, Term.nodeLen, hw]
  exact h.of_iff fun ρ _ ↦ initIn_iff.symm

/-- The unmarked part of a condition of the model belongs to the model (family `ASet E`). -/
theorem real_unmarkedIn {E : ZFSet.{u}} (hE : E ∈ N) (hEω : ∀ y ∈ E, y ⊆ ZFSet.omega)
    {p : Set (List ℕ)} (hp : Real N p) (n : ℕ) (t : List ℕ) :
    Real N (pNorm.unmarked p n (pNorm.Init {T | Real N T} (ASet E) p n) t) := by
  have hI : ∀ {w : (ℕ → ZFSet.{u}) → List ℕ}, Term N w →
      DefinablePred N (fun ρ ↦ pNorm.Init {T | Real N T} (ASet E) p n (w ρ)) :=
    fun hw ↦ def_initIn hE hEω hp hw
  have h : STerm N (fun _ ↦ pNorm.unmarked p n (pNorm.Init {T | Real N T} (ASet E) p n) t) := by
    unfold CappedNorm.unmarked
    rdef [Term.nodePrefix, def_marked hI hp]
  exact STerm.real h

/-- A finite union of reals of the model is a real of the model. -/
theorem real_biUnion (F : Finset (List ℕ)) {V : List ℕ → Set (List ℕ)}
    (hV : ∀ w ∈ F, Real N (V w)) : Real N (⋃ w ∈ F, V w) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (real_empty (N := N))
  | insert a F _ ih =>
    rw [Finset.set_biUnion_insert]
    exact real_union (hV a (Finset.mem_insert_self a F))
      (ih fun w hw ↦ hV w (Finset.mem_insert_of_mem hw))

/-- **Lemma `one`, front form.** For a dense open set `E ∈ N` of conditions of `iterPoset N`,
below every condition `p` and for every `n` there are `q ≤ₙ p` and finitely many conditions
`V w ∈ E` below `q`, with stems `w`, such that every generic filter through `q` contains one
of them. -/
theorem exists_front_in {E : ZFSet.{u}} (hE : E ∈ N) (hdense : (iterPoset N).IsDense E)
    (hopen : ∀ y ∈ E, ∀ x, (iterPoset N).Le x y → x ∈ E) (hEP : E ⊆ iterP N)
    {p : ZFSet.{u}} (hp : p ∈ iterP N) (n : ℕ) :
    ∃ q ∈ iterP N, pNorm.LeN n (rd (List ℕ) q) (rd (List ℕ) p) ∧
      ∃ (F : Finset (List ℕ)) (V : List ℕ → ZFSet.{u}),
        (∀ w ∈ F, V w ∈ E ∧ (iterPoset N).Le (V w) q) ∧
        ∀ H, IsGeneric (iterPoset N) H → q ∈ H → ∃ w ∈ F, V w ∈ H := by
  classical
  obtain ⟨hpR, hpc, hpe⟩ := rd_of_mem_iterP hp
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
  set q : Set (List ℕ) := ⋃ w ∈ F, V w with hqdef
  have hqP : (st q : ZFSet.{u}) ∈ iterP N := mem_iterP.mpr ⟨q, hqR, hqc, rfl⟩
  have hVq : ∀ w ∈ F, V w ⊆ q := fun w hw ↦ Set.subset_biUnion_of_mem (u := V) hw
  refine ⟨st q, hqP, by rw [rd_st]; exact hqle, F, fun w ↦ st (V w), fun w hw ↦ ?_, ?_⟩
  · obtain ⟨hVw, hVE, hVc, -⟩ := hV w hw
    exact ⟨hVE, iterPoset_le_st.mpr ⟨hVw, hqR, hVc, hqc, hVq w hw⟩⟩
  · intro H hH hqH
    -- the dense set: below some `V w`, or incompatible with `q`
    have hle : (iterPoset N).le ∈ N := (iterPoset N).le_mem
    have hPN : (iterPoset N).P ∈ N := (iterPoset N).P_mem
    obtain ⟨Z, hZ, -, hZe⟩ := exists_isFiniteIn (F.image fun w ↦ (st (V w) : ZFSet.{u}))
      fun y hy ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        exact hVR w hw
    have hqN : (st q : ZFSet.{u}) ∈ N := hqR
    set D : ZFSet.{u} := ZFSet.sep (fun r ↦ (∃ v ∈ Z, ZFSet.pair r v ∈ (iterPoset N).le) ∨
      ¬ ∃ r' ∈ (iterPoset N).P, ZFSet.pair r' r ∈ (iterPoset N).le ∧
        ZFSet.pair r' (st q) ∈ (iterPoset N).le) (iterPoset N).P with hDdef
    have hDN : D ∈ N := sep_mem_of_definable (by zfdef) hPN
    have hDd : (iterPoset N).IsDense D := by
      intro x hx
      by_cases hc : (iterPoset N).Compat x (st q)
      · obtain ⟨r, hrP, hrx, hrq⟩ := hc
        obtain ⟨R, hR, hRc, rfl⟩ := mem_iterPoset_P.mp hrP
        obtain ⟨-, -, -, -, hRq⟩ := iterPoset_le_st.mp hrq
        obtain ⟨w, hw, hwR, hcone⟩ := hfront R hRc hRq
        have hcR : Real N (CappedNorm.cone R w) := real_cone hR w
        have hcc : pNorm.IsCond (CappedNorm.cone R w) := hRc.cone hwR
        have hcP : (st (CappedNorm.cone R w) : ZFSet.{u}) ∈ (iterPoset N).P :=
          mem_iterPoset_P.mpr ⟨_, hcR, hcc, rfl⟩
        have hcRle : (iterPoset N).Le (st (CappedNorm.cone R w)) (st R) :=
          iterPoset_le_st.mpr ⟨hcR, hR, hcc, hRc, CappedNorm.cone_subset⟩
        refine ⟨_, ZFSet.mem_sep.mpr ⟨hcP, .inl ⟨st (V w), ?_, ?_⟩⟩, hcRle.trans hrx⟩
        · rw [hZe, Finset.mem_image]
          exact ⟨w, hw, rfl⟩
        · obtain ⟨hVw, -, hVc, -⟩ := hV w hw
          exact iterPoset_le_st.mpr ⟨hcR, hVw, hcc, hVc, hcone⟩
      · exact ⟨x, ZFSet.mem_sep.mpr ⟨hx, .inr hc⟩, ForcingPoset.Le.refl hx⟩
    obtain ⟨r, hrH, hrD⟩ := hH.meets_dense D hDN hDd
    rcases (ZFSet.mem_sep.mp hrD).2 with ⟨v, hvZ, hrv⟩ | hinc
    · rw [hZe, Finset.mem_image] at hvZ
      obtain ⟨w, hw, rfl⟩ := hvZ
      have hrv' : (iterPoset N).Le r (st (V w)) := hrv
      exact ⟨w, hw, hH.upward hrH hrv'.mem_right hrv'⟩
    · exact (hinc (hH.toIsFilter.compat hrH hqH)).elim

/-- **Lemma `one`.** Over a countable transitive model `M`, if `p` forces a name `τ` into a
ground set `a`, there is `q ≤ₙ p` on which the value of `τ` is read by a finite table: finitely
many conditions `V w` below `q`, each forcing `τ = b w` with `b w ∈ a`, one of which belongs to
every generic filter through `q`. -/
theorem exists_reading (M : CTM.{u}) {τ a : ZFSet.{u}} (hτ : τ ∈ M.carrier)
    (hτn : IsName (iterPoset M.carrier).P τ) (ha : a ∈ M.carrier)
    {p : ZFSet.{u}} (hp : p ∈ iterP M.carrier)
    (hpa : ∀ G, IsGeneric (iterPoset M.carrier) G → p ∈ G → val G τ ∈ a) (n : ℕ) :
    ∃ q ∈ iterP M.carrier, pNorm.LeN n (rd (List ℕ) q) (rd (List ℕ) p) ∧
      ∃ (F : Finset (List ℕ)) (V : List ℕ → ZFSet.{u}) (b : List ℕ → ZFSet.{u}),
        (∀ w ∈ F, b w ∈ a ∧ (iterPoset M.carrier).Le (V w) q) ∧
        ∀ G, IsGeneric (iterPoset M.carrier) G → q ∈ G → ∃ w ∈ F, V w ∈ G ∧ val G τ = b w := by
  classical
  set P := iterPoset M.carrier with hPdef
  have hone : P.one ∈ M.carrier := P.one_mem
  have hle : P.le ∈ M.carrier := P.le_mem
  have hPN : P.P ∈ M.carrier := P.P_mem
  have hpN : p ∈ M.carrier := trans hPN hp
  have hF3 := definable3_forcesEq P
  have hC2 := definable2_check (M := M.carrier) hone
  -- the conditions incompatible with `p` or deciding the value of `τ`
  set E : ZFSet.{u} := ZFSet.sep (fun r ↦
      (¬ ∃ s ∈ P.P, ZFSet.pair s r ∈ P.le ∧ ZFSet.pair s p ∈ P.le) ∨
      ∃ b ∈ a, ∃ c ∈ M.carrier, c = check P.one b ∧ ForcesEq P r τ c) P.P with hEdef
  have hEN : E ∈ M.carrier := sep_mem_of_definable (by zfdef [hF3, hC2]) hPN
  have hEP : E ⊆ P.P := ZFSet.sep_subset
  have hdec {r : ZFSet.{u}} (hr : r ∈ P.P) (hrp : P.Compat r p) :
      r ∈ E ↔ ∃ b ∈ a, ForcesEq P r τ (check P.one b) := by
    rw [hEdef, ZFSet.mem_sep]
    constructor
    · rintro ⟨-, h | ⟨b, hb, c, -, rfl, hc⟩⟩
      · exact (h hrp).elim
      · exact ⟨b, hb, hc⟩
    · rintro ⟨b, hb, hc⟩
      exact ⟨hr, .inr ⟨b, hb, _, check_mem hone (trans ha hb), rfl, hc⟩⟩
  have hdense : P.IsDense E := by
    intro x hx
    by_cases hc : P.Compat x p
    · obtain ⟨r, hr, hrx, hrp⟩ := hc
      obtain ⟨G, hG, hrG⟩ := exists_generic M P hr
      have hpG : p ∈ G := hG.upward hrG hp hrp
      have hva := hpa G hG hpG
      have hbM : val G τ ∈ M.carrier := trans ha hva
      have heq : val G τ = val G (check P.one (val G τ)) := (val_check hG.one_mem _).symm
      obtain ⟨s, hsG, hs⟩ := (truth_eq hG hτ (check_mem hone hbM) hτn
        (isName_check P.one_mem_P _)).mp heq
      obtain ⟨t, htG, htr, hts⟩ := hG.directed hrG hsG
      have htP : t ∈ P.P := hG.subset htG
      refine ⟨t, (hdec htP ⟨t, htP, ForcingPoset.Le.refl htP, htr.trans hrp⟩).mpr
        ⟨_, hva, ForcesEq.mono hs hts⟩, htr.trans hrx⟩
    · exact ⟨x, ZFSet.mem_sep.mpr ⟨hx, .inl hc⟩, ForcingPoset.Le.refl hx⟩
  have hopen : ∀ y ∈ E, ∀ x, P.Le x y → x ∈ E := by
    intro y hy x hxy
    have hxP : x ∈ P.P := hxy.mem_left
    rcases (ZFSet.mem_sep.mp hy).2 with hinc | ⟨b, hb, c, hcM, hc, hF⟩
    · refine ZFSet.mem_sep.mpr ⟨hxP, .inl fun ⟨s, hs, hsx, hsp⟩ ↦ hinc ⟨s, hs, ?_, hsp⟩⟩
      exact ForcingPoset.Le.trans (poset := P) hsx hxy
    · exact ZFSet.mem_sep.mpr ⟨hxP, .inr ⟨b, hb, c, hcM, hc, ForcesEq.mono hF hxy⟩⟩
  obtain ⟨q, hqP, hqle, F, V, hV, hgen⟩ := exists_front_in hEN hdense hopen hEP hp n
  -- every `V w` is below `p`, hence decides `τ`
  have hqp : P.Le q p := by
    obtain ⟨Q, hQ, hQc, rfl⟩ := mem_iterP.mp hqP
    obtain ⟨T, hT, hTc, rfl⟩ := mem_iterP.mp hp
    rw [rd_st, rd_st] at hqle
    exact iterPoset_le_st.mpr ⟨hQ, hT, hQc, hTc, hqle.subset⟩
  have hb : ∀ w ∈ F, ∃ b ∈ a, ForcesEq P (V w) τ (check P.one b) := fun w hw ↦ by
    obtain ⟨hVE, hVq⟩ := hV w hw
    have hVP : V w ∈ P.P := hVq.mem_left
    exact (hdec hVP ⟨V w, hVP, ForcingPoset.Le.refl hVP, hVq.trans hqp⟩).mp hVE
  choose! b hba hbF using hb
  refine ⟨q, hqP, hqle, F, V, b, fun w hw ↦ ⟨hba w hw, (hV w hw).2⟩, fun G hG hqG ↦ ?_⟩
  obtain ⟨w, hw, hVG⟩ := hgen G hG hqG
  have hbM : b w ∈ M.carrier := trans ha (hba w hw)
  refine ⟨w, hw, hVG, ?_⟩
  have h := (truth_eq hG hτ (check_mem hone hbM) hτn (isName_check P.one_mem_P _)).mpr
    ⟨V w, hVG, hbF w hw⟩
  rw [h, val_check hG.one_mem]

end E1154.CTM.Iterand
