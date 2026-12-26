import E1154.CTM.TailLocalize
import E1154.CTM.TailCone

/-!
# Names read off the generic filter through a ground relation (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4 and §6, proof of Proposition `tail`):
the tail system is evaluated at the generic branches. Above the stage, the path oracle (the
nodes of the generic branches at the coordinates of a condition) is a set of numbers read off the
generic filter; below the stage, the frozen nodes are a set of numbers of the stage model. Both
are given here by one construction: a ground relation `A ⊆ ω × P` and the name of the set of `m`
paired in `A` with some condition of the filter.

* `relName P A`: that name; `relName_mem`, `isName_relName`, `mem_val_relName`, `val_relName`;
* `RelSet I PP TS κ χ C`: the pairs `(⟨κ i, t⟩, r)` with `i ∈ I` under `C`, `t ∈ ω`, `r ∈ PP` and
  `(r, (χ i, t)) ∈ TS`, a set of every transitive model containing the data (`relSet_mem`); with
  `TS` the ground set `ThroughSet` of `ThroughC` triples, `pair_mem_relSet_through` and
  `mem_val_relSet_through` read it as nodes `s` on the branch at the coordinate `χ i`;
* over the ground model, for a `P_γ`-generic `K`: the path relation `pathRel` (coordinates
  `η ∈ dom q` with `θ ⊆ η ∈ ξ`, coded by `ecode`) and the frozen relation `frozenRel`
  (coordinates `η ∈ dom q ∩ θ`), with `pathRel_mem`, `frozenRel_mem`, `mem_val_pathRel`,
  `mem_val_frozenRel`; `exists_throughC_restrict`: below `θ ⊆ γ`, a branch is read off the trace
  of the filter on `P_θ` (`mem_val_frozenRel_restrict`);
* over the stage model `N = M[G_θ]`, with the coordinates given by codes `c` (`zfNat c ∈ Rall`,
  coordinate `apply preSet (zfNat c)`): `pathRelQ` for a forcing poset `Q` of `N` below the last
  poset (the quotient of `stage_quotient_generic'`, `quotientP_subset`), with `pathRelQ_mem`,
  `isName_pathRelQ`, `mem_val_pathRelQ`; the frozen data `frozenD`, a set of numbers, and
  `st_frozenD_mem`: its code is a set of `N` (`st_frozenD_eq`: the domain of a `RelSet` over the
  generic set of the stage).

Search record (26 Dec 2026): topology-by-example `Layer009` (`check`, `val_check`, `mem_val`,
`isName_check`, `definable2_check`, `genericSet_mem_genericExtension`, `subset_genericExtension`),
`Layer004` (`pairSep_mem`, `dom_mem`, `apply_mem`), `PartitionForcing.Definability` (`DefTerm`,
`Definable2.app`), `FilterMiller.Calculus` (`Term.natPair`), `ProperIteration.Stages`
(`upTo`, `generic_upTo`), WP2's `ThroughSet`, `pair_mem_throughSet`, `throughSet_mem`,
`isApplyD_pure`, `throughC_restrict`, `throughC_dom`, `pureDelta0_definablePred`, and
`TailFusionCanon.OmRel` (a name of the same shape, for one fixed relation) are used as they are.
No name over a ground relation of pairs `(m, r)` was found in the repository or in
topology-by-example; `relName` and `RelSet` fill that gap.
-/

universe u

namespace E1154.CTM.Iterand

noncomputable section

open TopologyByExample.Forcing TransitiveModel FilterMiller

/-! ### The name of a relation with the generic filter -/

section Rel

variable {V : Set ZFSet.{u}} [TransitiveModel V]

/-- The name of the set of `m` paired in `A` with some condition of the filter:
`{(m̌, r) | (m, r) ∈ A}`. -/
def relName (P' : ForcingPoset V) (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun σ r ↦ ∃ m ∈ dom A, σ = check P'.one m ∧ ZFSet.pair m r ∈ A)
    (dom (check P'.one (dom A))) (ran A)

theorem mem_relName {P' : ForcingPoset V} {A z : ZFSet.{u}} :
    z ∈ relName P' A ↔ ∃ m r, ZFSet.pair m r ∈ A ∧ z = ZFSet.pair (check P'.one m) r := by
  unfold relName
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨σ, -, r, -, rfl, m, -, rfl, hmr⟩
    exact ⟨m, r, hmr, rfl⟩
  · rintro ⟨m, r, hmr, rfl⟩
    have hm : m ∈ dom A := mem_dom.mpr ⟨r, hmr⟩
    exact ⟨check P'.one m, mem_dom_check.mpr ⟨m, hm, rfl⟩, r, mem_ran.mpr ⟨m, hmr⟩, rfl, m, hm,
      rfl, hmr⟩

theorem relName_mem (P' : ForcingPoset V) {A : ZFSet.{u}} (hA : A ∈ V) : relName P' A ∈ V := by
  have ht := TransitiveModel.trans (M := V)
  have hn := TransitiveModel.nonempty (M := V)
  have hck : DefinablePred V (fun ρ ↦ ρ 1 = check P'.one (ρ 0)) := definable2_check P'.one_mem
  -- variables: `m, σ, r` at `0, 1, 2`
  have h : DefinablePred V (fun ρ ↦ ∃ m ∈ dom A, ρ 0 = check P'.one m ∧ ZFSet.pair m (ρ 1) ∈ A) :=
    (DefinablePred.bex_const ht (dom_mem hA) (hck.and
      (Delta0Pred.pair_mem_const ht hn hA 0 2).toDefinable)).of_iff fun _ _ ↦ Iff.rfl
  unfold relName
  refine TransitiveModel.pairSep_mem ?_ ?_ ?_
  · exact h
  · exact dom_mem (check_mem P'.one_mem (dom_mem hA))
  · exact ran_mem hA

theorem isName_relName (P' : ForcingPoset V) {A X : ZFSet.{u}} (hA : A ⊆ X.prod P'.P) :
    IsName P'.P (relName P' A) := by
  rw [isName_iff]
  intro z hz
  obtain ⟨m, r, hmr, rfl⟩ := mem_relName.mp hz
  exact ⟨check P'.one m, r, rfl, (ZFSet.pair_mem_prod.mp (hA hmr)).2, isName_check P'.one_mem_P m⟩

theorem mem_val_relName (P' : ForcingPoset V) {A x : ZFSet.{u}} {K : Set ZFSet.{u}}
    (hK : P'.one ∈ K) : x ∈ val K (relName P' A) ↔ ∃ r ∈ K, ZFSet.pair x r ∈ A := by
  rw [mem_val]
  constructor
  · rintro ⟨σ, p, hσp, hp, rfl⟩
    obtain ⟨m, r, hmr, he⟩ := mem_relName.mp hσp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    rw [val_check hK]
    exact ⟨_, hp, hmr⟩
  · rintro ⟨r, hr, hxr⟩
    exact ⟨check P'.one x, r, mem_relName.mpr ⟨x, r, hxr, rfl⟩, hr, val_check hK x⟩

theorem val_relName (P' : ForcingPoset V) {A : ZFSet.{u}} {K : Set ZFSet.{u}}
    (hA : A ⊆ ZFSet.omega.prod P'.P) (hK : P'.one ∈ K) :
    val K (relName P' A) = ZFSet.sep (fun m ↦ ∃ r ∈ K, ZFSet.pair m r ∈ A) ZFSet.omega := by
  ext x
  rw [mem_val_relName P' hK, ZFSet.mem_sep]
  constructor
  · rintro ⟨r, hr, hxr⟩
    exact ⟨(ZFSet.pair_mem_prod.mp (hA hxr)).1, r, hr, hxr⟩
  · exact fun h ↦ h.2

/-! ### Relations of codes, conditions and triples -/

/-- The pairs `(⟨κ i, t⟩, r)` with `i ∈ I` under `C`, `t ∈ ω`, `r ∈ PP` and `(r, (χ i, t)) ∈ TS`. -/
def RelSet (I PP TS : ZFSet.{u}) (κ χ : ZFSet.{u} → ZFSet.{u})
    (C : ZFSet.{u} → ZFSet.{u} → Prop) : ZFSet.{u} :=
  ZFSet.sep (fun z ↦ ∃ i ∈ I, C i (χ i) ∧ ∃ t ∈ ZFSet.omega, ∃ r ∈ PP,
      z = ZFSet.pair (zfNat (Nat.pair (nt (κ i)) (nt t))) r ∧
        ZFSet.pair r (ZFSet.pair (χ i) t) ∈ TS) (ZFSet.omega.prod PP)

theorem pair_mem_relSet {I PP TS x r : ZFSet.{u}} {κ χ : ZFSet.{u} → ZFSet.{u}}
    {C : ZFSet.{u} → ZFSet.{u} → Prop} :
    ZFSet.pair x r ∈ RelSet I PP TS κ χ C ↔ r ∈ PP ∧ ∃ i ∈ I, C i (χ i) ∧ ∃ t ∈ ZFSet.omega,
      x = zfNat (Nat.pair (nt (κ i)) (nt t)) ∧ ZFSet.pair r (ZFSet.pair (χ i) t) ∈ TS := by
  unfold RelSet
  rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨-, hr⟩, i, hi, hC, t, ht, r', -, he, hTS⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hr, i, hi, hC, t, ht, rfl, hTS⟩
  · rintro ⟨hr, i, hi, hC, t, ht, rfl, hTS⟩
    exact ⟨⟨zfNat_mem_omega _, hr⟩, i, hi, hC, t, ht, r, hr, rfl, hTS⟩

theorem relSet_subset {I PP TS : ZFSet.{u}} {κ χ : ZFSet.{u} → ZFSet.{u}}
    {C : ZFSet.{u} → ZFSet.{u} → Prop} : RelSet I PP TS κ χ C ⊆ ZFSet.omega.prod PP := by
  intro z hz
  unfold RelSet at hz
  exact (ZFSet.mem_sep.mp hz).1

/-- `y = zfNat ⟨nt a, nt b⟩` is definable. -/
theorem definable3_zfNatPair :
    Definable3 V (fun y a b ↦ y = zfNat (Nat.pair (nt a) (nt b))) := by
  have hNP : DefinablePred V (fun ρ ↦ de ℕ (ρ 0) = Nat.pair (de ℕ (ρ 1)) (de ℕ (ρ 2))) :=
    Term.natPair (N := V) (Term.ofDef (N := V) (α := ℕ) (DefTerm.var 0))
      (Term.ofDef (N := V) (α := ℕ) (DefTerm.var 1))
  refine ((DefinablePred.mem_const (M := V) TransitiveModel.omega_mem 0).and hNP).of_iff
    fun ρ _ ↦ ?_
  show (ρ 0 ∈ ZFSet.omega ∧ nt (ρ 0) = Nat.pair (nt (ρ 1)) (nt (ρ 2))) ↔
    ρ 0 = zfNat (Nat.pair (nt (ρ 1)) (nt (ρ 2)))
  constructor
  · rintro ⟨h0, h⟩
    rw [← h, zfNat_nt h0]
  · intro h
    rw [h, nt_zfNat]
    exact ⟨zfNat_mem_omega _, rfl⟩

/-- `y = apply f x`, for a parameter `f`, is definable. -/
theorem definable2_apply {f : ZFSet.{u}} (hf : f ∈ V) : Definable2 V (fun y x ↦ y = apply f x) :=
  ((pureDelta0_definablePred (N := V) (isApplyD_pure 0 2 1)).spec hf).of_iff
    fun _ _ ↦ isApplyD_iff

/-- `y = id x` is definable. -/
theorem definable2_id : Definable2 V (fun y x ↦ y = id x) :=
  (DefinablePred.eq (M := V) TransitiveModel.nonempty 0 1).of_iff fun _ _ ↦ Iff.rfl

theorem relSet_mem {I PP TS : ZFSet.{u}} {κ χ : ZFSet.{u} → ZFSet.{u}}
    {C : ZFSet.{u} → ZFSet.{u} → Prop} (hI : I ∈ V) (hPP : PP ∈ V) (hTS : TS ∈ V)
    (hκ : Definable2 V (fun y x ↦ y = κ x)) (hκm : ∀ x ∈ V, κ x ∈ V)
    (hχ : Definable2 V (fun y x ↦ y = χ x)) (hχm : ∀ x ∈ V, χ x ∈ V)
    (hC : Definable2 V C) : RelSet I PP TS κ χ C ∈ V := by
  have ht := TransitiveModel.trans (M := V)
  have hω : ZFSet.omega.{u} ∈ V := TransitiveModel.omega_mem
  -- variables: `r, t, i, z` at `0, 1, 2, 3`
  have hF : DefTerm V (fun ρ ↦ zfNat (Nat.pair (nt (κ (ρ 2))) (nt (ρ 1)))) :=
    DefTerm.app2 (F := fun a b ↦ zfNat (Nat.pair (nt a) (nt b))) definable3_zfNatPair
      (fun _ _ _ _ ↦ ht hω (zfNat_mem_omega _)) (DefTerm.app1 hκ hκm (DefTerm.var 2))
      (DefTerm.var 1)
  have hX : DefTerm V (fun ρ ↦ χ (ρ 2)) := DefTerm.app1 hχ hχm (DefTerm.var 2)
  have h3 : DefinablePred V (fun ρ ↦
      ρ 3 = ZFSet.pair (zfNat (Nat.pair (nt (κ (ρ 2))) (nt (ρ 1)))) (ρ 0) ∧
        ZFSet.pair (ρ 0) (ZFSet.pair (χ (ρ 2)) (ρ 1)) ∈ TS) :=
    (DefinablePred.eq' (DefTerm.var 3) (DefTerm.pair hF (DefTerm.var 0))).and
      (DefinablePred.mem' (DefTerm.pair (DefTerm.var 0) (DefTerm.pair hX (DefTerm.var 1)))
        (DefTerm.const hTS))
  -- variables: `i, z` at `0, 1`
  have h2 : DefinablePred V (fun ρ ↦ ∃ t ∈ ZFSet.omega, ∃ r ∈ PP,
      ρ 1 = ZFSet.pair (zfNat (Nat.pair (nt (κ (ρ 0))) (nt t))) r ∧
        ZFSet.pair r (ZFSet.pair (χ (ρ 0)) t) ∈ TS) :=
    (DefinablePred.bex_const ht hω (DefinablePred.bex_const ht hPP h3)).of_iff
      fun _ _ ↦ Iff.rfl
  have h1 : DefinablePred V (fun ρ ↦ C (ρ 0) (χ (ρ 0)) ∧ ∃ t ∈ ZFSet.omega, ∃ r ∈ PP,
      ρ 1 = ZFSet.pair (zfNat (Nat.pair (nt (κ (ρ 0))) (nt t))) r ∧
        ZFSet.pair r (ZFSet.pair (χ (ρ 0)) t) ∈ TS) :=
    (Definable2.app hC (DefTerm.var 0) (DefTerm.app1 hχ hχm (DefTerm.var 0))).and h2
  have h0 : Definable1 V (fun z ↦ ∃ i ∈ I, C i (χ i) ∧ ∃ t ∈ ZFSet.omega, ∃ r ∈ PP,
      z = ZFSet.pair (zfNat (Nat.pair (nt (κ i)) (nt t))) r ∧
        ZFSet.pair r (ZFSet.pair (χ i) t) ∈ TS) :=
    (DefinablePred.bex_const ht hI h1).of_iff fun _ _ ↦ Iff.rfl
  unfold RelSet
  exact TransitiveModel.sep_mem_of_definable h0 (TransitiveModel.prod_mem hω hPP)

/-! ### Reading triples of `ThroughSet` -/

theorem nt_en_list (s : List ℕ) : nt (en.{u} s) = Encodable.encode s := nt_zfNat _

/-- With the triples of `ThroughSet`, the pairs of `RelSet` are the codes `⟨κ i, s⟩` of the nodes
`s` on the branch at the coordinate `χ i`. -/
theorem pair_mem_relSet_through (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {I PP x r : ZFSet.{u}}
    {κ χ : ZFSet.{u} → ZFSet.{u}} {C : ZFSet.{u} → ZFSet.{u} → Prop}
    (hPP : PP ⊆ (csIterPoset M (iterSpec M) hβ).P) :
    ZFSet.pair x r ∈ RelSet I PP (ThroughSet M hβ) κ χ C ↔ r ∈ PP ∧ ∃ i ∈ I, C i (χ i) ∧
      ∃ s : List ℕ, x = zfNat (Nat.pair (nt (κ i)) (Encodable.encode s)) ∧
        ∃ hη : χ i ∈ aleph2In M.carrier, ThroughC M hη r (en s) := by
  rw [pair_mem_relSet]
  refine and_congr_right fun hr ↦ exists_congr fun i ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl, hTS⟩
    obtain ⟨s, rfl⟩ : ∃ s : List ℕ, en s = t := ⟨de (List ℕ) t, en_de ht⟩
    obtain ⟨-, hη, hth⟩ := (pair_mem_throughSet M hβ).mp hTS
    exact ⟨s, by rw [nt_en_list], hη, hth⟩
  · rintro ⟨s, rfl, hη, hth⟩
    refine ⟨en s, en_mem_omega s, by rw [nt_en_list], (pair_mem_throughSet M hβ).mpr
      ⟨⟨hPP hr, ((mem_csIterP (iterSpec M) hβ).mp (hPP hr)).2.2.1 (throughC_dom hth),
        en_mem_omega s⟩, hη, hth⟩⟩

/-- The value of the name of a relation of `ThroughSet` triples: the codes `⟨κ i, s⟩` with `s`
on the branch at `χ i` through some condition of the filter. -/
theorem mem_val_relSet_through (M : CTM.{u}) {β : ZFSet.{u}}
    (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {I PP x : ZFSet.{u}}
    {κ χ : ZFSet.{u} → ZFSet.{u}} {C : ZFSet.{u} → ZFSet.{u} → Prop}
    (hPP : PP ⊆ (csIterPoset M (iterSpec M) hβ).P) (P' : ForcingPoset V) {K : Set ZFSet.{u}}
    (hone : P'.one ∈ K) (hKP : ∀ r ∈ K, r ∈ PP) :
    x ∈ val K (relName P' (RelSet I PP (ThroughSet M hβ) κ χ C)) ↔
      ∃ i ∈ I, C i (χ i) ∧ ∃ s : List ℕ,
        (∃ hη : χ i ∈ aleph2In M.carrier, ∃ r ∈ K, ThroughC M hη r (en s)) ∧
          x = zfNat (Nat.pair (nt (κ i)) (Encodable.encode s)) := by
  rw [mem_val_relName P' hone]
  constructor
  · rintro ⟨r, hr, hmem⟩
    obtain ⟨-, i, hi, hC, s, rfl, hη, hth⟩ := (pair_mem_relSet_through M hβ hPP).mp hmem
    exact ⟨i, hi, hC, s, ⟨hη, r, hr, hth⟩, rfl⟩
  · rintro ⟨i, hi, hC, s, ⟨hη, r, hr, hth⟩, rfl⟩
    exact ⟨r, hr, (pair_mem_relSet_through M hβ hPP).mpr ⟨hKP r hr, i, hi, hC, s, rfl, hη, hth⟩⟩

end Rel

/-! ### Over the ground model: the path oracle and the frozen nodes -/

section Ground

variable (M : CTM.{u}) {γ : ZFSet.{u}}
  (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- The path relation of a condition `q`: the codes `⟨e η, s⟩` (`e η = nt (ecode η)`) with
`η ∈ dom q`, `θ ⊆ η ∈ ξ`, and the conditions of `P_γ` through `s` at `η`. -/
def pathRel (θ ξ q ecode : ZFSet.{u}) : ZFSet.{u} :=
  RelSet (dom q) (csIterPoset M (iterSpec M) hγ).P (ThroughSet M hγ) (fun η ↦ apply ecode η) id
    (fun η _ ↦ θ ⊆ η ∧ η ∈ ξ)

/-- The frozen relation of a condition `q`: as `pathRel`, at the coordinates `η ∈ dom q ∩ θ`. -/
def frozenRel (θ q ecode : ZFSet.{u}) : ZFSet.{u} :=
  RelSet (dom q) (csIterPoset M (iterSpec M) hγ).P (ThroughSet M hγ) (fun η ↦ apply ecode η) id
    (fun η _ ↦ η ∈ θ)

theorem pair_mem_pathRel {θ ξ q ecode x r : ZFSet.{u}} :
    ZFSet.pair x r ∈ pathRel M hγ θ ξ q ecode ↔ r ∈ (csIterPoset M (iterSpec M) hγ).P ∧
      ∃ η ∈ dom q, (θ ⊆ η ∧ η ∈ ξ) ∧ ∃ s : List ℕ,
        x = zfNat (Nat.pair (nt (apply ecode η)) (Encodable.encode s)) ∧
          ∃ hη : η ∈ aleph2In M.carrier, ThroughC M hη r (en s) := by
  unfold pathRel
  exact pair_mem_relSet_through M hγ fun _ h ↦ h

theorem pair_mem_frozenRel {θ q ecode x r : ZFSet.{u}} :
    ZFSet.pair x r ∈ frozenRel M hγ θ q ecode ↔ r ∈ (csIterPoset M (iterSpec M) hγ).P ∧
      ∃ η ∈ dom q, η ∈ θ ∧ ∃ s : List ℕ,
        x = zfNat (Nat.pair (nt (apply ecode η)) (Encodable.encode s)) ∧
          ∃ hη : η ∈ aleph2In M.carrier, ThroughC M hη r (en s) := by
  unfold frozenRel
  exact pair_mem_relSet_through M hγ fun _ h ↦ h

theorem pathRel_mem {θ ξ q ecode : ZFSet.{u}} (hθ : θ ∈ M.carrier) (hξ : ξ ∈ M.carrier)
    (hq : q ∈ M.carrier) (he : ecode ∈ M.carrier) : pathRel M hγ θ ξ q ecode ∈ M.carrier := by
  have hC : Definable2 M.carrier (fun η (_ : ZFSet.{u}) ↦ θ ⊆ η ∧ η ∈ ξ) :=
    ((DefinablePred.subset' (DefTerm.const hθ) (DefTerm.var 0)).and
      (DefinablePred.mem_const hξ 0)).of_iff fun _ _ ↦ Iff.rfl
  unfold pathRel
  exact relSet_mem (dom_mem hq) (csIterPoset M (iterSpec M) hγ).P_mem (throughSet_mem M hγ)
    (definable2_apply he) (fun _ hx ↦ apply_mem he hx) definable2_id (fun _ hx ↦ hx) hC

theorem frozenRel_mem {θ q ecode : ZFSet.{u}} (hθ : θ ∈ M.carrier) (hq : q ∈ M.carrier)
    (he : ecode ∈ M.carrier) : frozenRel M hγ θ q ecode ∈ M.carrier := by
  have hC : Definable2 M.carrier (fun η (_ : ZFSet.{u}) ↦ η ∈ θ) :=
    (DefinablePred.mem_const hθ 0).of_iff fun _ _ ↦ Iff.rfl
  unfold frozenRel
  exact relSet_mem (dom_mem hq) (csIterPoset M (iterSpec M) hγ).P_mem (throughSet_mem M hγ)
    (definable2_apply he) (fun _ hx ↦ apply_mem he hx) definable2_id (fun _ hx ↦ hx) hC

theorem isName_pathRel {θ ξ q ecode : ZFSet.{u}} :
    IsName (csIterPoset M (iterSpec M) hγ).P
      (relName (csIterPoset M (iterSpec M) hγ) (pathRel M hγ θ ξ q ecode)) := by
  unfold pathRel
  exact isName_relName _ relSet_subset

theorem isName_frozenRel {θ q ecode : ZFSet.{u}} :
    IsName (csIterPoset M (iterSpec M) hγ).P
      (relName (csIterPoset M (iterSpec M) hγ) (frozenRel M hγ θ q ecode)) := by
  unfold frozenRel
  exact isName_relName _ relSet_subset

/-- **The path oracle.** For a `P_γ`-generic `K`: the codes `⟨e η, s⟩` with `θ ⊆ η ∈ ξ`,
`η ∈ dom q`, and `s` on the generic branch at `η`. -/
theorem mem_val_pathRel {θ ξ q ecode x : ZFSet.{u}} {K : Set ZFSet.{u}}
    (hK : IsGeneric (csIterPoset M (iterSpec M) hγ) K) :
    x ∈ val K (relName (csIterPoset M (iterSpec M) hγ) (pathRel M hγ θ ξ q ecode)) ↔
      ∃ η ∈ dom q, (θ ⊆ η ∧ η ∈ ξ) ∧ ∃ s : List ℕ,
        (∃ hη : η ∈ aleph2In M.carrier, ∃ r ∈ K, ThroughC M hη r (en s)) ∧
          x = zfNat (Nat.pair (nt (apply ecode η)) (Encodable.encode s)) := by
  unfold pathRel
  exact mem_val_relSet_through M hγ (fun _ h ↦ h) _ hK.one_mem fun _ hr ↦ hK.subset hr

/-- **The frozen nodes.** For a `P_γ`-generic `K`: the codes `⟨e η, s⟩` with `η ∈ dom q ∩ θ`
and `s` on the generic branch at `η`. -/
theorem mem_val_frozenRel {θ q ecode x : ZFSet.{u}} {K : Set ZFSet.{u}}
    (hK : IsGeneric (csIterPoset M (iterSpec M) hγ) K) :
    x ∈ val K (relName (csIterPoset M (iterSpec M) hγ) (frozenRel M hγ θ q ecode)) ↔
      ∃ η ∈ dom q, η ∈ θ ∧ ∃ s : List ℕ,
        (∃ hη : η ∈ aleph2In M.carrier, ∃ r ∈ K, ThroughC M hη r (en s)) ∧
          x = zfNat (Nat.pair (nt (apply ecode η)) (Encodable.encode s)) := by
  unfold frozenRel
  exact mem_val_relSet_through M hγ (fun _ h ↦ h) _ hK.one_mem fun _ hr ↦ hK.subset hr

end Ground

/-- **Restriction.** Below a stage `θ ⊆ γ`, a branch of a `P_γ`-generic is read off its trace on
`P_θ`. -/
theorem exists_throughC_restrict (M : CTM.{u}) {γ θ : ZFSet.{u}}
    (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))
    (hθ : θ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hθγ : θ ⊆ γ)
    {K : Set ZFSet.{u}} (hK : IsGeneric (csIterPoset M (iterSpec M) hγ) K)
    {η t : ZFSet.{u}} (hη : η ∈ aleph2In M.carrier) (hηθ : η ∈ θ) :
    (∃ r ∈ K, ThroughC M hη r t) ↔
      ∃ r ∈ K, r ∈ (csIterPoset M (iterSpec M) hθ).P ∧ ThroughC M hη r t := by
  constructor
  · rintro ⟨r, hr, hth⟩
    have hrP : r ∈ (csIterPoset M (iterSpec M) hγ).P := hK.subset hr
    have hle := csIter_le_restrict_self (iterSpec M) hθ hγ hθγ hrP
    refine ⟨restrict r θ, hK.upward hr hle.mem_right hle,
      (csIter_le_restrict (iterSpec M) hθ hγ (ForcingPoset.Le.refl hrP)).mem_left, ?_⟩
    exact (throughC_restrict hη ((mem_csIterP (iterSpec M) hγ).mp hrP).2.1 hηθ
      ((csIter_isOrdinal (iterSpec M) hθ).isTransitive η hηθ)).mpr hth
  · rintro ⟨r, hr, -, hth⟩
    exact ⟨r, hr, hth⟩

/-- The frozen nodes, read off the trace of the filter on `P_θ`. -/
theorem mem_val_frozenRel_restrict (M : CTM.{u}) {γ : ZFSet.{u}}
    (hγ : γ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) {θ q ecode x : ZFSet.{u}}
    {K : Set ZFSet.{u}} (hK : IsGeneric (csIterPoset M (iterSpec M) hγ) K)
    (hθ : θ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hθγ : θ ⊆ γ) :
    x ∈ val K (relName (csIterPoset M (iterSpec M) hγ) (frozenRel M hγ θ q ecode)) ↔
      ∃ η ∈ dom q, η ∈ θ ∧ ∃ s : List ℕ,
        (∃ hη : η ∈ aleph2In M.carrier, ∃ r ∈ K,
          r ∈ (csIterPoset M (iterSpec M) hθ).P ∧ ThroughC M hη r (en s)) ∧
          x = zfNat (Nat.pair (nt (apply ecode η)) (Encodable.encode s)) := by
  rw [mem_val_frozenRel M hγ hK]
  exact exists_congr fun η ↦ and_congr_right fun _ ↦ and_congr_right fun hηθ ↦
    exists_congr fun s ↦ and_congr_left fun _ ↦ exists_congr fun hη ↦
      exists_throughC_restrict M hγ hθ hθγ hK hη hηθ

/-! ### Over the stage model: coordinates given by codes -/

/-- The path relation over the stage model: the codes `⟨c, s⟩` with `zfNat c ∈ Rall`,
`θ ⊆ apply preSet (zfNat c)`, and the conditions of `QP` through `s` at that coordinate. -/
def pathRelQ (M : CTM.{u}) (QP θ Rall preSet : ZFSet.{u}) : ZFSet.{u} :=
  RelSet Rall QP (ThroughSet M (ZFSet.mem_insert _ _)) id (fun c ↦ apply preSet c)
    (fun c η ↦ c ∈ ZFSet.omega ∧ θ ⊆ η)

theorem pair_mem_pathRelQ {M : CTM.{u}} {QP θ Rall preSet x r : ZFSet.{u}}
    (hQP : QP ⊆ (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).P) :
    ZFSet.pair x r ∈ pathRelQ M QP θ Rall preSet ↔ r ∈ QP ∧ ∃ c : ℕ, zfNat c ∈ Rall ∧
      θ ⊆ apply preSet (zfNat c) ∧ ∃ s : List ℕ, x = zfNat (Nat.pair c (Encodable.encode s)) ∧
        ∃ hη : apply preSet (zfNat c) ∈ aleph2In M.carrier, ThroughC M hη r (en s) := by
  unfold pathRelQ
  rw [pair_mem_relSet_through M _ hQP]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i, hi, ⟨hiω, hθi⟩, s, rfl, hη, hth⟩
    obtain ⟨c, rfl⟩ := mem_omega_iff.mp hiω
    exact ⟨c, hi, hθi, s, by simp only [id_eq, nt_zfNat], hη, hth⟩
  · rintro ⟨c, hc, hθc, s, rfl, hη, hth⟩
    exact ⟨zfNat c, hc, ⟨zfNat_mem_omega c, hθc⟩, s, by simp only [id_eq, nt_zfNat], hη, hth⟩

/-- The conditions of the quotient of `stage_quotient_generic'` are conditions of the last
poset. -/
theorem quotientP_subset {N : Set ZFSet.{u}} [TransitiveModel N] {M : CTM.{u}}
    {Q : ForcingPoset N} {G : Set ZFSet.{u}} {θ : ZFSet.{u}}
    (hQ : Q.P = ZFSet.sep (fun r ↦ restrict r θ ∈ G)
      (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).P) :
    Q.P ⊆ (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).P := by
  rw [hQ]
  exact fun _ h ↦ (ZFSet.mem_sep.mp h).1

theorem pathRelQ_mem {M : CTM.{u}} {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G)
    {θ : ZFSet.{u}} (hθ : θ ∈ aleph2In M.carrier)
    (Q : ForcingPoset (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier)
    {Rall preSet : ZFSet.{u}}
    (hR : Rall ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier)
    (hpre : preSet ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier) :
    pathRelQ M Q.P θ Rall preSet ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier := by
  have hMN : M.carrier ⊆ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier :=
    subset_genericExtension _ (ProperIteration.generic_upTo hG hθ).one_mem
  have hθN : θ ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier :=
    hMN (csIter_mem_M (iterSpec M) (ZFSet.mem_insert_of_mem _ hθ))
  have hω : ZFSet.omega.{u} ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier :=
    TransitiveModel.omega_mem
  have hC : Definable2 (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier
      (fun c η ↦ c ∈ ZFSet.omega ∧ θ ⊆ η) :=
    ((DefinablePred.mem_const hω 0).and
      (DefinablePred.subset' (DefTerm.const hθN) (DefTerm.var 1))).of_iff fun _ _ ↦ Iff.rfl
  unfold pathRelQ
  exact relSet_mem hR Q.P_mem (hMN (throughSet_mem M (ZFSet.mem_insert _ _))) definable2_id
    (fun _ hx ↦ hx) (definable2_apply hpre) (fun _ hx ↦ apply_mem hpre hx) hC

theorem isName_pathRelQ {N : Set ZFSet.{u}} [TransitiveModel N] {M : CTM.{u}}
    (Q : ForcingPoset N) {θ Rall preSet : ZFSet.{u}} :
    IsName Q.P (relName Q (pathRelQ M Q.P θ Rall preSet)) := by
  unfold pathRelQ
  exact isName_relName _ relSet_subset

/-- **The path oracle over the stage model.** For a `Q`-generic `H`: the codes `⟨c, s⟩` with
`zfNat c ∈ Rall`, `θ ⊆ apply preSet (zfNat c)`, and `s` on the branch of `H` at that
coordinate. -/
theorem mem_val_pathRelQ {N : Set ZFSet.{u}} [TransitiveModel N] {M : CTM.{u}}
    (Q : ForcingPoset N) (hQP : Q.P ⊆ (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)).P)
    {θ Rall preSet x : ZFSet.{u}} {H : Set ZFSet.{u}} (hH : IsGeneric Q H) :
    x ∈ val H (relName Q (pathRelQ M Q.P θ Rall preSet)) ↔
      ∃ c : ℕ, zfNat c ∈ Rall ∧ θ ⊆ apply preSet (zfNat c) ∧ ∃ s : List ℕ,
        (∃ hη : apply preSet (zfNat c) ∈ aleph2In M.carrier, ∃ r ∈ H, ThroughC M hη r (en s)) ∧
          x = zfNat (Nat.pair c (Encodable.encode s)) := by
  rw [mem_val_relName Q hH.one_mem]
  constructor
  · rintro ⟨r, hr, hmem⟩
    obtain ⟨-, c, hc, hθc, s, rfl, hη, hth⟩ := (pair_mem_pathRelQ hQP).mp hmem
    exact ⟨c, hc, hθc, s, ⟨hη, r, hr, hth⟩, rfl⟩
  · rintro ⟨c, hc, hθc, s, ⟨hη, r, hr, hth⟩, rfl⟩
    exact ⟨r, hr, (pair_mem_pathRelQ hQP).mpr ⟨hH.subset hr, c, hc, hθc, s, rfl, hη, hth⟩⟩

/-- The frozen data of the stage: the codes `⟨c, s⟩` with `zfNat c ∈ Rall`, the coordinate
`apply preSet (zfNat c)` below `θ`, and `s` on the generic branch there. -/
def frozenD (M : CTM.{u}) (G : Set ZFSet.{u}) (θ Rall preSet : ZFSet.{u}) : Set ℕ :=
  {m | ∃ c : ℕ, zfNat c ∈ Rall ∧ apply preSet (zfNat c) ∈ θ ∧
    ∃ hη : apply preSet (zfNat c) ∈ aleph2In M.carrier, ∃ s : List ℕ,
      (∃ r ∈ G, ThroughC M hη r (en s)) ∧ m = Nat.pair c (Encodable.encode s)}

theorem mem_frozenD {M : CTM.{u}} {G : Set ZFSet.{u}} {θ Rall preSet : ZFSet.{u}} {m : ℕ} :
    m ∈ frozenD M G θ Rall preSet ↔ ∃ c : ℕ, zfNat c ∈ Rall ∧ apply preSet (zfNat c) ∈ θ ∧
      ∃ hη : apply preSet (zfNat c) ∈ aleph2In M.carrier, ∃ s : List ℕ,
        (∃ r ∈ G, ThroughC M hη r (en s)) ∧ m = Nat.pair c (Encodable.encode s) :=
  Iff.rfl

theorem mem_upTo_iff {M : CTM.{u}} {S : CSIterSpec M (aleph2In M.carrier)} {θ r : ZFSet.{u}}
    {G : Set ZFSet.{u}} :
    r ∈ ProperIteration.upTo (S := S) θ G ↔ r ∈ csIterP M S θ ∧ r ∈ G :=
  Iff.rfl

/-- The code of the frozen data is the domain of a `RelSet` over the generic set of the stage. -/
theorem st_frozenD_eq {M : CTM.{u}} {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G)
    {θ : ZFSet.{u}} (hθ : θ ∈ aleph2In M.carrier) {Rall preSet : ZFSet.{u}} :
    (st (frozenD M G θ Rall preSet) : ZFSet.{u}) =
      dom (RelSet Rall (genericSet (csIterPoset M (iterSpec M) (ZFSet.mem_insert_of_mem _ hθ))
          (ProperIteration.upTo (S := iterSpec M) θ G))
        (ThroughSet M (ZFSet.mem_insert_of_mem _ hθ)) id (fun c ↦ apply preSet c)
        (fun c η ↦ c ∈ ZFSet.omega ∧ η ∈ θ)) := by
  have hsub := (ProperIteration.generic_upTo hG hθ).subset
  have hPP : genericSet (csIterPoset M (iterSpec M) (ZFSet.mem_insert_of_mem _ hθ))
      (ProperIteration.upTo (S := iterSpec M) θ G) ⊆
        (csIterPoset M (iterSpec M) (ZFSet.mem_insert_of_mem _ hθ)).P :=
    fun _ h ↦ hsub ((mem_genericSet hsub).mp h)
  have hθγ := csIter_subset_kappa (iterSpec M) (ZFSet.mem_insert_of_mem _ hθ)
  ext x
  rw [mem_st, mem_dom]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨c, hc, hcθ, hη, s, hr, rfl⟩ := mem_frozenD.mp hm
    obtain ⟨r, hrG, hrP, hth⟩ := (exists_throughC_restrict M (ZFSet.mem_insert _ _)
      (ZFSet.mem_insert_of_mem _ hθ) hθγ hG hη hcθ).mp hr
    refine ⟨r, (pair_mem_relSet_through M _ hPP).mpr
      ⟨(mem_genericSet hsub).mpr (mem_upTo_iff.mpr ⟨hrP, hrG⟩), zfNat c, hc,
        ⟨zfNat_mem_omega c, hcθ⟩, s, ?_, hη, hth⟩⟩
    show zfNat (Nat.pair c (Encodable.encode s)) = _
    simp only [id_eq, nt_zfNat]
  · rintro ⟨r, hmem⟩
    obtain ⟨hrK, i, hi, ⟨hiω, hiθ⟩, s, rfl, hη, hth⟩ :=
      (pair_mem_relSet_through M _ hPP).mp hmem
    obtain ⟨c, rfl⟩ := mem_omega_iff.mp hiω
    obtain ⟨hrP, hrG⟩ := mem_upTo_iff.mp ((mem_genericSet hsub).mp hrK)
    refine ⟨Nat.pair c (Encodable.encode s),
      mem_frozenD.mpr ⟨c, hi, hiθ, hη, s, ⟨r, hrG, hth⟩, rfl⟩, ?_⟩
    show _ = zfNat (Nat.pair c (Encodable.encode s))
    simp only [id_eq, nt_zfNat]

/-- **The frozen data is a set of the stage model.** -/
theorem st_frozenD_mem {M : CTM.{u}} {G : Set ZFSet.{u}}
    (hG : IsGeneric (csIterPoset M (iterSpec M) (ZFSet.mem_insert _ _)) G)
    {θ : ZFSet.{u}} (hθ : θ ∈ aleph2In M.carrier) {Rall preSet : ZFSet.{u}}
    (hR : Rall ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier)
    (hpre : preSet ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier) :
    (st (frozenD M G θ Rall preSet) : ZFSet.{u}) ∈
      (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier := by
  have hMN : M.carrier ⊆ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier :=
    subset_genericExtension _ (ProperIteration.generic_upTo hG hθ).one_mem
  have hθN : θ ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier :=
    hMN (csIter_mem_M (iterSpec M) (ZFSet.mem_insert_of_mem _ hθ))
  have hGθ : genericSet (csIterPoset M (iterSpec M) (ZFSet.mem_insert_of_mem _ hθ))
      (ProperIteration.upTo (S := iterSpec M) θ G) ∈
        (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier :=
    genericSet_mem_genericExtension _ (ProperIteration.generic_upTo hG hθ).toIsFilter
  have hω : ZFSet.omega.{u} ∈ (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier :=
    TransitiveModel.omega_mem
  have hC : Definable2 (M.extend _ (ProperIteration.generic_upTo hG hθ)).carrier
      (fun c η ↦ c ∈ ZFSet.omega ∧ η ∈ θ) :=
    ((DefinablePred.mem_const hω 0).and (DefinablePred.mem_const hθN 1)).of_iff
      fun _ _ ↦ Iff.rfl
  rw [st_frozenD_eq hG hθ]
  exact dom_mem (relSet_mem hR hGθ (hMN (throughSet_mem M (ZFSet.mem_insert_of_mem _ hθ)))
    definable2_id (fun _ hx ↦ hx) (definable2_apply hpre) (fun _ hx ↦ apply_mem hpre hx) hC)

end

end E1154.CTM.Iterand
