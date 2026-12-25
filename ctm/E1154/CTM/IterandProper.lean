import TopologyByExample.Forcing.Proper.Basic
import TopologyByExample.Forcing.ProperIteration.Pic
import TopologyByExample.Forcing.Internal.Selector
import E1154.CTM.IterandPoset

/-!
# Axiom A for the iterand inside every model (WP2, S4-S5)

The paper's tree forcing `iterPoset N` (`IterandPoset`) satisfies Baumgartner's Axiom A inside
every transitive model `N`, in the internal form `IsAxiomAIn` of topology-by-example: the orders
`≤ₙ` of `CappedNorm.LeN` form a sequence belonging to `N`, fusion sequences in `N` have lower
bounds (`CappedNorm.fusion`), and below every condition there is a `≤ₙ`-stronger one which is
compatible with only finitely many members of a given antichain of `N`
(`CappedNorm.exists_finite_compat`). Hence the poset is proper in `N` and satisfies the
isomorphism condition (`IsPicIn`), the hypothesis on the iterands of the countable support
iteration.

The work is in the definability layer: `LeN`, the height `ell`, the conditions, cones, the marked
nodes of the front construction and the set of unmarked nodes are definable over `N`, so the
trees built in the proofs of `fusion` and `exists_finite_compat` from trees of `N` belong to `N`.

## Search record (25 Dec 2026)

Reused from topology-by-example@bc1c08a (read with `gh api`, built only in CI):
* the template is `Sacks/Fusion.lean` (`sacksLeAtSet`, `exists_sacksLeSeq`, `sacks_fusion`,
  `sacks_axiomA_compat`, `sacksPoset_isAxiomA`): the shape of the three clauses, `delta0_compat`
  for the set of compatible members of an antichain;
* `IsAxiomAIn`, `isProperIn_of_isAxiomA` (`Proper/Basic.lean`), `isPicIn_of_countable`
  (`ProperIteration/Pic.lean`) and the countability argument of `isPicIn_of_finSeqs`
  (`ProperIteration/Iterands.lean`);
* `exists_selector_of_definable` (`Internal/Selector.lean`) for the sequence of orders;
* `isFiniteIn_empty`, `isFiniteIn_insert`, `isFiniteIn_of_subset`, `isCountableIn_of_isFiniteIn`
  (`Layer006`, `Layer008`);
* the definability calculus `Coded`, `Term`, `STerm`, `ex_real`, `all_real`, `rel2`,
  `Term.finset`, `Term.finMem`, `rdef` (`FilterMiller/Reals.lean`, `Calculus.lean`), `zfdef`
  (`PartitionForcing/Definability.lean`).
* Mathlib: `Encodable`, `Denumerable (List ℕ)`, `Finset.induction_on`.

New here: the numbering of finite sets of nodes, the definability of the tree notions of
`IterandTree` for the paper's norm, the sequence `leSeq` and `iterPoset_isAxiomA`,
`iterPoset_isProper`, `iterPoset_isPic`.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller ProperIteration

/-! ### Finite sets of nodes as numbered objects -/

/-- Finite sets of nodes are numbered through the binary codes of the sets of their numbers. -/
instance codedFinList : Coded (Finset (List ℕ)) where
  enc W := FilterMiller.code (W.image Encodable.encode)
  dec m := (fs m).image (Denumerable.ofNat (List ℕ))
  dec_enc W := by
    ext a
    simp
  enc_dec m := by
    have h : ((fs m).image (Denumerable.ofNat (List ℕ))).image Encodable.encode = fs m := by
      ext a
      simp
    show FilterMiller.code (((fs m).image (Denumerable.ofNat (List ℕ))).image Encodable.encode) = m
    rw [h, code_fs]

/-! ### The tree notions in arithmetic form -/

/-- `NormGe` with quantifiers over numbered objects only. -/
def NormGeArith (T : Set (List ℕ)) (n K : ℕ) : Prop :=
  ∀ s : List ℕ, s ∈ T → K ≤ s.length → ∃ F : Finset ℕ, NorGe n (s, F) ∧
    ∀ o : ℕ, o ∈ F → s ++ [o] ∈ T

theorem normGe_iff_arith {T : Set (List ℕ)} {n K : ℕ} :
    pNorm.NormGe T n K ↔ NormGeArith T n K := by
  unfold CappedNorm.NormGe NormGeArith
  refine forall₂_congr fun s _ ↦ imp_congr_right fun _ ↦ ?_
  rw [CappedNorm.le_norAt_iff]
  refine exists_congr fun F ↦ and_congr Iff.rfl ⟨fun h o ho ↦ h _ ⟨o, ho, rfl⟩, ?_⟩
  rintro h t ⟨o, ho, rfl⟩
  exact h o ho

/-- The conditions with quantifiers over numbered objects only. -/
def CondArith (T : Set (List ℕ)) : Prop :=
  (∀ s : List ℕ, s ∈ T → FullArith s) ∧ ([] : List ℕ) ∈ T ∧
    (∀ t : List ℕ, t ∈ T → ∀ s : List ℕ, s <+: t → s ∈ T) ∧
    (∀ s : List ℕ, s ∈ T → ∃ o : ℕ, s ++ [o] ∈ T) ∧ ∀ n : ℕ, ∃ K : ℕ, pNorm.NormGe T n K

theorem isCond_iff_condArith {T : Set (List ℕ)} : pNorm.IsCond T ↔ CondArith T := by
  constructor
  · rintro ⟨hT, hn⟩
    exact ⟨fun s hs ↦ mem_full_iff_arith.mp (hT.full hs), hT.nil_mem,
      fun t ht s hst ↦ hT.prefix_mem ht hst, hT.succ, hn⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h2, fun ht hst ↦ h3 _ ht _ hst, fun s hs ↦ mem_full_iff_arith.mpr (h1 s hs), h4⟩, h5⟩

/-- The witnesses of `Marked` with quantifiers over numbered objects only. -/
def WitArith (p : Set (List ℕ)) (n : ℕ) (Init : List ℕ → Prop) (u : List ℕ)
    (W : Finset (List ℕ)) : Prop :=
  u ∈ W ∧ (∀ w : List ℕ, w ∈ W → w ∈ p) ∧ (∀ w : List ℕ, w ∈ W → u <+: w) ∧
    (∀ w : List ℕ, w ∈ W → ¬ w = u → ∃ v : List ℕ, v ∈ W ∧ ∃ o : ℕ, w = v ++ [o]) ∧
    ∀ w : List ℕ, w ∈ W → (Init w ∧ ¬ (pNorm.wsucc W w).Nonempty) ∨
      ((pNorm.wsucc W w).Nonempty ∧ NorGe n (w, pNorm.wsucc W w))

/-- The trees whose codes lie in `A`. -/
def ASet (A : ZFSet.{u}) : Set (Set (List ℕ)) := {a | st a ∈ A}

variable (N : Set ZFSet.{u}) [TransitiveModel N]

/-- The dense open family of the antichain clause, for the antichain `A`. -/
def DSet (A : ZFSet.{u}) : Set (Set (List ℕ)) :=
  {U | (∃ a ∈ ASet A, U ⊆ a) ∨ ∀ a ∈ ASet A, ¬ pNorm.Compat {T | Real N T} U a}

/-- The predicate `Init` of the front construction with quantifiers over reals only. -/
def InitArith (A : ZFSet.{u}) (p : Set (List ℕ)) (n : ℕ) (w : List ℕ) : Prop :=
  ∃ V : Set (List ℕ), Real N V ∧
    ((∃ a : Set (List ℕ), Real N a ∧ st a ∈ A ∧ V ⊆ a) ∨
      ∀ a : Set (List ℕ), Real N a → st a ∈ A →
        ¬ ∃ R : Set (List ℕ), Real N R ∧ pNorm.IsCond R ∧ R ⊆ V ∧ R ⊆ a) ∧
    pNorm.IsCond V ∧ V ⊆ p ∧ V ⊆ CappedNorm.cone V w ∧ w ∈ V ∧ pNorm.NormGe V n w.length

variable {N}

theorem init_iff {A : ZFSet.{u}} (hA : A ∈ N) {p : Set (List ℕ)} {n : ℕ} {w : List ℕ} :
    pNorm.Init {T | Real N T} (DSet N A) p n w ↔ InitArith N A p n w := by
  have hR {a : Set (List ℕ)} (ha : (st a : ZFSet.{u}) ∈ A) : Real N a := trans hA ha
  simp only [CappedNorm.Init, InitArith, DSet, ASet, CappedNorm.Compat, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨V, hV, hD, h⟩
    refine ⟨V, hV, ?_, h⟩
    rcases hD with ⟨a, ha, hVa⟩ | hD
    · exact .inl ⟨a, hR ha, ha, hVa⟩
    · exact .inr fun a _ ha ↦ hD a ha
  · rintro ⟨V, hV, hD, h⟩
    refine ⟨V, hV, ?_, h⟩
    rcases hD with ⟨a, -, ha, hVa⟩ | hD
    · exact .inl ⟨a, ha, hVa⟩
    · exact .inr fun a ha ↦ hD a (hR ha) ha

theorem st_mem_iff {A : ZFSet.{u}} (hAω : ∀ y ∈ A, y ⊆ ZFSet.omega) {T : Set (List ℕ)} :
    st T ∈ A ↔ ∃ y ∈ A, ∀ m ∈ (ZFSet.omega : ZFSet.{u}), m ∈ y ↔ de (List ℕ) m ∈ T := by
  constructor
  · intro h
    refine ⟨_, h, fun m hm ↦ ?_⟩
    rw [st, ZFSet.mem_sep]
    exact and_iff_right hm
  · rintro ⟨y, hy, h⟩
    have he : st T = y := ZFSet.ext fun m ↦ by
      rw [st, ZFSet.mem_sep]
      exact ⟨fun ⟨hm, hT⟩ ↦ (h m hm).mpr hT,
        fun hm ↦ ⟨hAω y hy hm, (h m (hAω y hy hm)).mp hm⟩⟩
    rw [he]
    exact hy

/-! ### Definability over a transitive model -/

section Calculus

variable {a b : (ℕ → ZFSet.{u}) → ℕ} {w : (ℕ → ZFSet.{u}) → List ℕ}
  {T U : (ℕ → ZFSet.{u}) → Set (List ℕ)} {W : (ℕ → ZFSet.{u}) → Finset (List ℕ)}

/-- Membership of a node in a finite set of nodes is definable. -/
theorem def_memFin (hw : Term N w) (hW : Term N W) : DefinablePred N (fun ρ ↦ w ρ ∈ W ρ) := by
  have h := Term.finMem (Term.enc hw) (Term.fs (Term.enc hW))
  refine h.of_iff fun ρ _ ↦ ?_
  show Encodable.encode (w ρ) ∈ fs (FilterMiller.code ((W ρ).image Encodable.encode)) ↔ _
  simp only [fs_code, Finset.mem_image, Encodable.encode_injective.eq_iff, exists_eq_right]

/-- Large norms of families of options are definable. -/
theorem def_norGe {e : (ℕ → ZFSet.{u}) → List ℕ × Finset ℕ} (ha : Term N a) (he : Term N e) :
    DefinablePred N (fun ρ ↦ NorGe (a ρ) (e ρ)) := by
  have h : DefinablePred N (fun ρ ↦ NorArith (de ℕ (ρ 0)) (de (List ℕ × Finset ℕ) (ρ 1))) := by
    unfold NorArith OptArith
    rdef [Term.nodeLen, Term.finCard, Term.erdosNk, Term.erdosBk, Term.natPred]
  exact rel2 (R := NorGe) (h.of_iff fun ρ _ ↦ norGe_iff.symm) ha he

/-- The successors of a node inside a finite set of nodes are definable. -/
theorem term_wsucc (hW : Term N W) (hw : Term N w) :
    Term N (fun ρ ↦ pNorm.wsucc (W ρ) (w ρ)) := by
  refine Term.finset ?_
  have h : DefinablePred N (fun ρ ↦ OptArith (w (fun n ↦ ρ (n + 1))).length (de ℕ (ρ 0)) ∧
      w (fun n ↦ ρ (n + 1)) ++ [de ℕ (ρ 0)] ∈ W (fun n ↦ ρ (n + 1))) := by
    unfold OptArith
    rdef [def_memFin, Term.nodeLen, Term.nodeSnoc, Term.finCard, Term.erdosNk, Term.erdosBk,
      hw, hW]
  exact h.of_iff fun ρ _ ↦
    ((CappedNorm.mem_wsucc (Φ := pNorm)).trans (and_congr_left' mem_pNorm_opts)).symm

/-- `NormGe` is definable. -/
theorem def_normGe (hT : STerm N T) (ha : Term N a) (hb : Term N b) :
    DefinablePred N (fun ρ ↦ pNorm.NormGe (T ρ) (a ρ) (b ρ)) := by
  have h : DefinablePred N (fun ρ ↦ NormGeArith (T ρ) (a ρ) (b ρ)) := by
    unfold NormGeArith
    rdef [def_norGe, Term.nodeLen, Term.nodeSnoc, hT, ha, hb]
  exact h.of_iff fun ρ _ ↦ normGe_iff_arith.symm

/-- The height `ell` is definable. -/
theorem term_ell (hT : STerm N T) (ha : Term N a) : Term N (fun ρ ↦ pNorm.ell (a ρ) (T ρ)) := by
  have h : DefinablePred N (fun ρ ↦
      ((∃ K : ℕ, pNorm.NormGe (T (fun n ↦ ρ (n + 1))) (a (fun n ↦ ρ (n + 1))) K) ∧
        pNorm.NormGe (T (fun n ↦ ρ (n + 1))) (a (fun n ↦ ρ (n + 1))) (de ℕ (ρ 0)) ∧
        ∀ K : ℕ, K < de ℕ (ρ 0) →
          ¬ pNorm.NormGe (T (fun n ↦ ρ (n + 1))) (a (fun n ↦ ρ (n + 1))) K) ∨
      ((¬ ∃ K : ℕ, pNorm.NormGe (T (fun n ↦ ρ (n + 1))) (a (fun n ↦ ρ (n + 1))) K) ∧
        de ℕ (ρ 0) = 0)) := by
    rdef [def_normGe, hT, ha]
  exact h.of_iff fun ρ _ ↦ (CappedNorm.ell_eq_iff (Φ := pNorm)).symm

/-- The orders `≤ₙ` are definable. -/
theorem def_leN (ha : Term N a) (hU : STerm N U) (hT : STerm N T) :
    DefinablePred N (fun ρ ↦ pNorm.LeN (a ρ) (U ρ) (T ρ)) := by
  unfold CappedNorm.LeN CappedNorm.Agree
  rdef [def_normGe, term_ell, Term.nodeLen, ha, hU, hT]

/-- Being a condition is definable. -/
theorem def_isCond (hT : STerm N T) : DefinablePred N (fun ρ ↦ pNorm.IsCond (T ρ)) := by
  have h : DefinablePred N (fun ρ ↦ CondArith (T ρ)) := by
    unfold CondArith FullArith OptArith
    rdef [def_normGe, Term.nodeLen, Term.nodeSnoc, Term.nodeGet, Term.nodePrefix, Term.finCard,
      Term.erdosNk, Term.erdosBk, hT]
  exact h.of_iff fun ρ _ ↦ isCond_iff_condArith.symm

/-- Cones are definable. -/
theorem sterm_cone (hT : STerm N T) (hw : Term N w) :
    STerm N (fun ρ ↦ CappedNorm.cone (T ρ) (w ρ)) := by
  unfold CappedNorm.cone
  rdef [Term.nodePrefix, hT, hw]

/-- Membership of the code of a definable set of nodes in a set of subsets of `ω` is
definable. -/
theorem def_st_mem {A : ZFSet.{u}} (hA : A ∈ N) (hAω : ∀ y ∈ A, y ⊆ ZFSet.omega)
    (hT : STerm N T) : DefinablePred N (fun ρ ↦ st (T ρ) ∈ A) := by
  have h1 : DefinablePred N (fun ρ ↦ de (List ℕ) (ρ 0) ∈ T (fun n ↦ ρ (n + 1 + 1))) := hT.shift
  have h : DefinablePred N (fun ρ ↦ ∃ y ∈ A, ∀ m ∈ (ZFSet.omega : ZFSet.{u}),
      m ∈ y ↔ de (List ℕ) m ∈ T ρ) := by
    zfdef [h1]
  exact h.of_iff fun ρ _ ↦ (st_mem_iff hAω).symm

/-- `Init` of the front construction is definable. -/
theorem def_init {A : ZFSet.{u}} (hA : A ∈ N) (hAω : ∀ y ∈ A, y ⊆ ZFSet.omega)
    {p : Set (List ℕ)} (hp : Real N p) {n : ℕ} (hw : Term N w) :
    DefinablePred N (fun ρ ↦ pNorm.Init {T | Real N T} (DSet N A) p n (w ρ)) := by
  have h : DefinablePred N (fun ρ ↦ InitArith N A p n (w ρ)) := by
    unfold InitArith
    rdef [def_isCond, def_normGe, sterm_cone, def_st_mem hA hAω, Term.nodeLen, hw]
  exact h.of_iff fun ρ _ ↦ (init_iff hA).symm

/-- Being marked is definable. -/
theorem def_marked {p : Set (List ℕ)} {n : ℕ} {Init : List ℕ → Prop}
    (hI : ∀ {w : (ℕ → ZFSet.{u}) → List ℕ}, Term N w → DefinablePred N (fun ρ ↦ Init (w ρ)))
    (hp : Real N p) (hw : Term N w) :
    DefinablePred N (fun ρ ↦ pNorm.Marked p n Init (w ρ)) := by
  have h : DefinablePred N (fun ρ ↦ ∃ W : Finset (List ℕ), WitArith p n Init (w ρ) W) := by
    unfold WitArith
    rdef [def_memFin, term_wsucc, def_norGe, Term.nodePrefix, Term.nodeSnoc, hI, hw]
  exact h.of_iff fun ρ _ ↦ exists_congr fun W ↦ (CappedNorm.isWitness_iff pNorm).symm

end Calculus

/-! ### Reals built in the proofs of fusion and of the antichain clause -/

theorem real_union {U T : Set (List ℕ)} (hU : Real N U) (hT : Real N T) : Real N (U ∪ T) :=
  STerm.real (STerm.union (STerm.const hU) (STerm.const hT))

theorem real_empty : Real N (∅ : Set (List ℕ)) := by
  have h : Real N {s : List ℕ | False} := STerm.real (STerm.setOf (DefinablePred.prop' False))
  rwa [Set.ofPred_false] at h

theorem real_cone {T : Set (List ℕ)} (hT : Real N T) (w : List ℕ) :
    Real N (CappedNorm.cone T w) :=
  STerm.real (sterm_cone (STerm.const hT) (Term.const w))

/-- The unmarked part of a condition of the model belongs to the model. -/
theorem real_unmarked {A : ZFSet.{u}} (hA : A ∈ N) (hAω : ∀ y ∈ A, y ⊆ ZFSet.omega)
    {p : Set (List ℕ)} (hp : Real N p) (n : ℕ) (t : List ℕ) :
    Real N (pNorm.unmarked p n (pNorm.Init {T | Real N T} (DSet N A) p n) t) := by
  have hI : ∀ {w : (ℕ → ZFSet.{u}) → List ℕ}, Term N w →
      DefinablePred N (fun ρ ↦ pNorm.Init {T | Real N T} (DSet N A) p n (w ρ)) :=
    fun hw ↦ def_init hA hAω hp hw
  have h : STerm N (fun _ ↦ pNorm.unmarked p n (pNorm.Init {T | Real N T} (DSet N A) p n) t) := by
    unfold CappedNorm.unmarked
    rdef [Term.nodePrefix, def_marked hI hp]
  exact STerm.real h

/-- A finite set of members of the model is a finite set of the model. -/
theorem exists_isFiniteIn (G : Finset ZFSet.{u}) (hG : ∀ x ∈ G, x ∈ N) :
    ∃ Z ∈ N, IsFiniteIn N Z ∧ ∀ x, x ∈ Z ↔ x ∈ G := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, empty_mem N, isFiniteIn_empty, fun x ↦ by simp⟩
  | insert a G _ ih =>
    obtain ⟨Z, hZ, hZf, hZe⟩ := ih fun x hx ↦ hG x (Finset.mem_insert_of_mem hx)
    have ha := hG a (Finset.mem_insert_self a G)
    exact ⟨insert a Z, insert_mem ha hZ, isFiniteIn_insert ha hZ hZf, fun x ↦ by
      rw [ZFSet.mem_insert_iff, Finset.mem_insert, hZe]⟩

/-! ### The conditions of the poset -/

variable {x y : ZFSet.{u}}

theorem rd_of_mem_iterP (hx : x ∈ iterP N) :
    Real N (rd (List ℕ) x) ∧ pNorm.IsCond (rd (List ℕ) x) ∧ x = st (rd (List ℕ) x) := by
  obtain ⟨T, hT, hc, rfl⟩ := mem_iterP.mp hx
  rw [rd_st]
  exact ⟨hT, hc, rfl⟩

theorem of_st_mem_iterP {T : Set (List ℕ)} (h : (st T : ZFSet.{u}) ∈ iterP N) :
    Real N T ∧ pNorm.IsCond T := by
  obtain ⟨T', hT', hc, he⟩ := mem_iterP.mp h
  obtain rfl := eq_of_st_eq he
  exact ⟨hT', hc⟩

/-- Compatibility in the poset is compatibility of trees witnessed by reals of the model. -/
theorem compat_st_iff {U T : Set (List ℕ)} (hU : (st U : ZFSet.{u}) ∈ iterP N)
    (hT : (st T : ZFSet.{u}) ∈ iterP N) :
    (iterPoset N).Compat (st U) (st T) ↔ pNorm.Compat {R | Real N R} U T := by
  obtain ⟨hUr, hUc⟩ := of_st_mem_iterP hU
  obtain ⟨hTr, hTc⟩ := of_st_mem_iterP hT
  constructor
  · rintro ⟨r, hr, hrU, hrT⟩
    obtain ⟨R, hR, hRc, rfl⟩ := mem_iterPoset_P.mp hr
    exact ⟨R, hR, hRc, (iterPoset_le_st.mp hrU).2.2.2.2, (iterPoset_le_st.mp hrT).2.2.2.2⟩
  · rintro ⟨R, hR, hRc, hRU, hRT⟩
    exact ⟨st R, mem_iterP.mpr ⟨R, hR, hRc, rfl⟩, iterPoset_le_st.mpr ⟨hR, hUr, hRc, hUc, hRU⟩,
      iterPoset_le_st.mpr ⟨hR, hTr, hRc, hTc, hRT⟩⟩

/-! ### The sequence of orders -/

variable (N) in
/-- The order `≤ₙ` between coded conditions, for `n ∈ ω`. -/
noncomputable def leAt (n : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z ↦ ∃ x ∈ iterP N, ∃ y ∈ iterP N, z = ZFSet.pair x y ∧
    pNorm.LeN (de ℕ n) (rd (List ℕ) x) (rd (List ℕ) y)) (ZFSet.prod (iterP N) (iterP N))

theorem pair_mem_leAt {n : ZFSet.{u}} : ZFSet.pair x y ∈ leAt N n ↔
    x ∈ iterP N ∧ y ∈ iterP N ∧ pNorm.LeN (de ℕ n) (rd (List ℕ) x) (rd (List ℕ) y) := by
  rw [leAt, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨-, x', hx, y', hy, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hx, hy, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨hx, hy⟩, x, hx, y, hy, rfl, h⟩

theorem definable3_leN : Definable3 N (fun n x y ↦
    pNorm.LeN (de ℕ n) (rd (List ℕ) x) (rd (List ℕ) y)) :=
  def_leN (a := fun ρ ↦ de ℕ (ρ 0)) (U := fun ρ ↦ rd (List ℕ) (ρ 1))
    (T := fun ρ ↦ rd (List ℕ) (ρ 2)) (.ofDef (.var 0)) (.ofDef (.var 1)) (.ofDef (.var 2))

theorem leAt_mem {n : ZFSet.{u}} (hn : n ∈ N) : leAt N n ∈ N := by
  have hP := iterP_mem (N := N)
  have hPP : ZFSet.prod (iterP N) (iterP N) ∈ N := prod_mem hP hP
  have hL := definable3_leN (N := N)
  exact sep_mem_of_definable (by zfdef [hL]) hPP

/-- The orders `≤ₙ` form a sequence belonging to the model. -/
theorem exists_leSeq : ∃ s ∈ N,
    ZFSet.IsFunc ZFSet.omega (powersetIn N (ZFSet.prod (iterP N) (iterP N))) s ∧
      ∀ n ∈ ZFSet.omega, apply s n = leAt N n := by
  have hP := iterP_mem (N := N)
  have hPP : ZFSet.prod (iterP N) (iterP N) ∈ N := prod_mem hP hP
  have hL := definable3_leN (N := N)
  obtain ⟨s, hs, hf, he⟩ := exists_selector_of_definable
    (P := fun n X ↦ ∀ z ∈ ZFSet.prod (iterP N) (iterP N), z ∈ X ↔
      ∃ x ∈ iterP N, ∃ y ∈ iterP N, z = ZFSet.pair x y ∧
        pNorm.LeN (de ℕ n) (rd (List ℕ) x) (rd (List ℕ) y))
    omega_mem (powersetIn_mem hPP) (by zfdef [hL]) fun n hn ↦
      ⟨leAt N n, (mem_powersetIn hPP).mpr ⟨leAt_mem (trans omega_mem hn), ZFSet.sep_subset⟩,
        fun z hz ↦ by rw [leAt, ZFSet.mem_sep]; exact and_iff_right hz⟩
  refine ⟨s, hs, hf, fun n hn ↦ ZFSet.ext fun z ↦ ?_⟩
  have hsub := ((mem_powersetIn hPP).mp (apply_mem_codomain hf hn)).2
  rw [leAt, ZFSet.mem_sep]
  constructor
  · intro hz
    exact ⟨hsub hz, (he n hn z (hsub hz)).mp hz⟩
  · rintro ⟨hz, h⟩
    exact (he n hn z hz).mpr h

/-! ### Axiom A -/

/-- **Axiom A** for the paper's tree forcing, inside every transitive model. -/
theorem iterPoset_isAxiomA : IsAxiomAIn N (iterPoset N) := by
  obtain ⟨s, hs, hf, he⟩ := exists_leSeq (N := N)
  have hde (k : ℕ) : de ℕ (zfNat.{u} k) = k := nt_zfNat k
  have hsucc (k : ℕ) : de ℕ (insert (zfNat.{u} k) (zfNat k) : ZFSet.{u}) = k + 1 :=
    nt_zfNat (k + 1)
  refine ⟨s, hs, isFunction_of_isFunc hf, dom_eq_of_isFunc hf, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    rw [he _ hn, he _ (ZFSet.omega_succ hn)]
    refine ⟨ZFSet.sep_subset, fun x hx ↦ ?_, fun x y z h h' ↦ ?_, fun x y h ↦ ?_,
      fun x y h ↦ ?_⟩
    · exact pair_mem_leAt.mpr ⟨hx, hx, CappedNorm.LeN.refl (rd_of_mem_iterP hx).2.1 _⟩
    · obtain ⟨hx, -, h⟩ := pair_mem_leAt.mp h
      obtain ⟨-, hz, h'⟩ := pair_mem_leAt.mp h'
      exact pair_mem_leAt.mpr ⟨hx, hz, h.trans (rd_of_mem_iterP hz).2.1 h'⟩
    · obtain ⟨hx, hy, h⟩ := pair_mem_leAt.mp h
      obtain ⟨hU, hUc, hxe⟩ := rd_of_mem_iterP hx
      obtain ⟨hT, hTc, hye⟩ := rd_of_mem_iterP hy
      rw [hxe, hye, iterPoset_le_st]
      exact ⟨hU, hT, hUc, hTc, h.subset⟩
    · obtain ⟨hx, hy, h⟩ := pair_mem_leAt.mp h
      rw [hsucc k] at h
      refine pair_mem_leAt.mpr ⟨hx, hy, ?_⟩
      rw [hde k]
      exact h.mono (rd_of_mem_iterP hy).2.1
  · intro r hr hr' hdesc
    have hfun := isFunction_of_isFunc hr'
    have hmem (k : ℕ) : apply r (zfNat.{u} k) ∈ iterP N :=
      apply_mem_codomain hr' (zfNat_mem_omega k)
    have hc (k : ℕ) : pNorm.IsCond (rd (List ℕ) (apply r (zfNat.{u} k))) :=
      (rd_of_mem_iterP (hmem k)).2.1
    have hle (k : ℕ) : pNorm.LeN k (rd (List ℕ) (apply r (zfNat.{u} (k + 1))))
        (rd (List ℕ) (apply r (zfNat.{u} k))) := by
      have h := hdesc _ (zfNat_mem_omega k)
      rw [he _ (zfNat_mem_omega k)] at h
      have h' := (pair_mem_leAt.mp h).2.2
      rw [hde k] at h'
      exact h'
    obtain ⟨hqc, hq⟩ :=
      CappedNorm.fusion (f := fun k ↦ rd (List ℕ) (apply r (zfNat.{u} k))) hc hle
    have hP := iterP_mem (N := N)
    have hX : ZFSet.sep (fun x ↦ ∀ m ∈ ZFSet.omega, ∀ y ∈ iterP N, ZFSet.pair m y ∈ r → x ∈ y)
        ZFSet.omega ∈ N :=
      sep_mem_of_definable (by zfdef) omega_mem
    have hI : (⋂ m, rd (List ℕ) (apply r (zfNat.{u} m))) = rd (List ℕ) (ZFSet.sep
        (fun x ↦ ∀ m ∈ ZFSet.omega, ∀ y ∈ iterP N, ZFSet.pair m y ∈ r → x ∈ y) ZFSet.omega) := by
      ext a
      simp only [Set.mem_iInter, rd, Set.mem_ofPred_eq, ZFSet.mem_sep, en_mem_omega, true_and]
      constructor
      · intro h m hm y _ hmy
        obtain ⟨k, rfl⟩ := mem_omega_iff.mp hm
        rw [← apply_eq_of_mem hfun hmy]
        exact h k
      · intro h k
        exact h _ (zfNat_mem_omega k) _ (hmem k)
          (pair_apply_mem hfun ((dom_eq_of_isFunc hr').symm ▸ zfNat_mem_omega k))
    have hreal : Real N (⋂ m, rd (List ℕ) (apply r (zfNat.{u} m))) := by
      rw [hI]
      exact real_rd hX
    refine ⟨st (⋂ m, rd (List ℕ) (apply r (zfNat.{u} m))),
      mem_iterP.mpr ⟨_, hreal, hqc, rfl⟩, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    rw [he _ hn, pair_mem_leAt, rd_st, hde k]
    exact ⟨mem_iterP.mpr ⟨_, hreal, hqc, rfl⟩, hmem k, hq k⟩
  · intro x hx n hn A hA hanti
    classical
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨hpR, hpc, -⟩ := rd_of_mem_iterP hx
    have hAP : ∀ y ∈ A, y ∈ iterP N := fun y hy ↦ hanti.1 hy
    have hAω : ∀ y ∈ A, y ⊆ ZFSet.omega := fun y hy ↦ by
      obtain ⟨T, -, -, rfl⟩ := mem_iterP.mp (hAP y hy)
      exact st_subset T
    have hanti' : ∀ a ∈ ASet A, ∀ b ∈ ASet A, pNorm.Compat {T | Real N T} a b → a = b := by
      intro a ha b hb hab
      have ha' : (st a : ZFSet.{u}) ∈ A := ha
      have hb' : (st b : ZFSet.{u}) ∈ A := hb
      by_contra hne
      exact hanti.2 _ ha' _ hb' (fun h ↦ hne (eq_of_st_eq h))
        ((compat_st_iff (hAP _ ha') (hAP _ hb')).mpr hab)
    obtain ⟨q, hq𝒞, hqc, hqle, hfin⟩ := CappedNorm.exists_finite_compat (Φ := pNorm)
      (𝒞 := {T | Real N T}) (𝒜 := ASet A) (p := rd (List ℕ) x) (n := k) hanti'
      (fun T hT w ↦ real_cone hT w) (fun U hU U' hU' ↦ real_union hU hU') real_empty
      (fun t ↦ real_unmarked hA hAω hpR k t) hpc
    have hqR : Real N q := hq𝒞
    have hqP : (st q : ZFSet.{u}) ∈ iterP N := mem_iterP.mpr ⟨q, hqR, hqc, rfl⟩
    refine ⟨st q, hqP, ?_, ?_⟩
    · rw [he _ hn, pair_mem_leAt, rd_st, hde k]
      exact ⟨hqP, hx, hqle⟩
    · have hqN : (st q : ZFSet.{u}) ∈ N := hqR
      have hSN : ZFSet.sep (fun a ↦ (iterPoset N).Compat (st q) a) A ∈ N := sep_mem_of_definable
        ((((iterPoset N).delta0_compat 0 1).toDefinable.spec hqN).of_iff fun _ _ ↦ by
          simp only [envCons_zero, envCons_succ]) hA
      refine isCountableIn_of_isFiniteIn hSN ?_
      obtain ⟨Z, hZ, hZf, hZe⟩ := exists_isFiniteIn (hfin.toFinset.image st) fun y hy ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        have ha' : (st a : ZFSet.{u}) ∈ A := (hfin.mem_toFinset.mp ha).1
        exact trans hA ha'
      refine isFiniteIn_of_subset hSN hZ (fun y hy ↦ ?_) hZf
      obtain ⟨hyA, hc⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨T, -, -, rfl⟩ := mem_iterP.mp (hAP _ hyA)
      have hT : T ∈ {a ∈ ASet A | pNorm.Compat {T | Real N T} q a} :=
        ⟨hyA, (compat_st_iff hqP (hAP _ hyA)).mp hc⟩
      rw [hZe, Finset.mem_image]
      exact ⟨T, hfin.mem_toFinset.mpr hT, rfl⟩

/-- The paper's tree forcing is proper in every transitive model. -/
theorem iterPoset_isProper : IsProperIn N (iterPoset N) :=
  isProperIn_of_isAxiomA _ iterPoset_isAxiomA

/-- The paper's tree forcing satisfies the isomorphism condition in every transitive model. -/
theorem iterPoset_isPic : IsPicIn N (iterPoset N) := by
  have h1 : aleph1In N ∈ N := aleph1In_mem
  have hc : IsCardinalIn N (aleph1In N) := isCardinalIn_aleph1In
  refine isPicIn_of_countable iterPoset_isProper fun x hx ↦ ?_
  obtain ⟨T, -, -, rfl⟩ := mem_iterP.mp hx
  exact subset_mem_heredCardLtIn_of_mem h1 hc (trans iterP_mem hx)
    (omega_mem_heredCardLtIn h1 hc omega_mem_aleph1In) (st_subset T)

end E1154.CTM.Iterand
