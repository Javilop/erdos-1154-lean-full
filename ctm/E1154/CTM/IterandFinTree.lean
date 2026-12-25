import E1154.CTM.IterandTreeIter
import E1154.CTM.FinTree.Basic

/-!
# The iterand as a `FinTreeIteration` (WP2, step 2 of `TailGeneric`)

`E1154/CTM/FinTree` ports the fusion files of topology-by-example's `TreeIteration` (the paper's
§5.3 for countable support iterations of tree forcings: `treeIterFusion`,
`treeIter_fusion_meet`, `treeIter_schedule`) to the class `FinTreeIteration`. That class has no
colour bound `narrow`, and its bounded test for `≤ₙ` may use four auxiliary parameters from every
transitive model. This file makes the paper's iterand an instance, `iterFinTree`.

* The fields `spec`, `proper`, `poset`, `eval`, `leAt`, `le`, `refl`, `fusion` are those of
  `IterandTreeIter`.
* The test: `LeN m U T` says `U ⊆ T`, `U` agrees with `T` up to the height `ell m T`, and the
  norms of `U` are at least `m` from that height on. Here `ell m T` is the least `K` from which
  the norms of `T` are at least `m`. Every quantifier ranges over `ω` or over a code, and the
  atomic relations are the graphs of `LongGe`, `IsFst`, `NorGe`, `IsKid` of `IterandPoset`
  (`iPar 7`, `iPar 8`, `iPar 11`, `iPar 12`, members of every transitive model by `iPar_mem`).
  The test is `iTest`, bounded by `iTest_pure`; `iTest_iff` gives its meaning.

## Search record (25 Dec 2026)

Reused: the clause `iCondOn` and its meaning `iCondOn_st` (`IterandPoset`), whose last conjunct
is `NormGeOn` below for fixed `n`, `K`; `iPar`, `iPar_mem`, `ball_st_iff`, `st_subset_st_iff`;
`CappedNorm.le_norAt_iff`, `ell_eq_iff`, `ell_le`, `IsCond.normGe_ell` (`IterandTree`);
topology-by-example's `PureDelta0` combinators (`Layer007`), `forall_omega`, `exists_omega`,
`mem_graph` (`FilterMiller/Poset`), `zfNat_mem_zfNat_iff`, `nt_zfNat`, `nt_of_notMem`.
topology-by-example has no bounded test for an arithmetical fusion order (its instances, Sacks
and Miller, compare trees of finite sequences directly).
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller

/-! ### The bounded test -/

/-- Norms at least `n` from the height `K` on: the last clause of `iCondOn` for fixed `n` and
`K`, with `w = ω`, `L = graph LongGe`, `F = graph IsFst`, `Nr = graph NorGe`,
`Kd = graph IsKid`. -/
def NormGeOn (w L F Nr Kd x n K : ZFSet.{u}) : Prop :=
  ∀ y ∈ x, ZFSet.pair K y ∈ L →
    ∃ e ∈ w, ZFSet.pair y e ∈ F ∧ ZFSet.pair n e ∈ Nr ∧ ∀ z ∈ w, ZFSet.pair e z ∈ Kd → z ∈ x

/-- Two codes have the same nodes of height at most `K`. -/
def AgreeOn (w L R T K : ZFSet.{u}) : Prop :=
  ∀ y ∈ w, (∀ j ∈ w, K ∈ j → ZFSet.pair j y ∉ L) → (y ∈ R ↔ y ∈ T)

/-- `≤ₘ` between codes; the `K` of the second clause is `ell m T`. -/
def LeAtOn (w L F Nr Kd R T m : ZFSet.{u}) : Prop :=
  R ⊆ T ∧ ∃ K ∈ w, NormGeOn w L F Nr Kd T m K ∧
    (∀ j ∈ w, j ∈ K → ¬ NormGeOn w L F Nr Kd T m j) ∧ AgreeOn w L R T K ∧
      NormGeOn w L F Nr Kd R m K

/-- The test, at the variables of `FinTree.treeParams`: the level is `ρ 4` when it is a number
and `0` otherwise, as for `de ℕ`. -/
def iTest (ρ : ℕ → ZFSet.{u}) : Prop :=
  ∃ m ∈ ρ 2, (m = ρ 4 ∨ (ρ 4 ∉ ρ 2 ∧ m = ∅)) ∧
    LeAtOn (ρ 2) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 0) (ρ 1) m

open PureDelta0 in
theorem normGeOn_pure (w L F Nr Kd x n K : ℕ) : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    NormGeOn (ρ w) (ρ L) (ρ F) (ρ Nr) (ρ Kd) (ρ x) (ρ n) (ρ K)) :=
  (ball x ((pair_mem (K + 1) 0 (L + 1)).imp (bex (w + 1) ((pair_mem 1 0 (F + 2)).and
    ((pair_mem (n + 2) 0 (Nr + 2)).and (ball (w + 2) ((pair_mem 1 0 (Kd + 3)).imp
      (PureDelta0.mem 0 (x + 3))))))))).of_iff fun _ ↦ Iff.rfl

open PureDelta0 in
theorem agreeOn_pure (w L R T K : ℕ) : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    AgreeOn (ρ w) (ρ L) (ρ R) (ρ T) (ρ K)) :=
  (ball w ((ball (w + 1) ((PureDelta0.mem (K + 2) 0).imp (pair_mem 0 1 (L + 2)).not)).imp
    ((PureDelta0.mem 0 (R + 1)).iff (PureDelta0.mem 0 (T + 1))))).of_iff fun _ ↦ Iff.rfl

open PureDelta0 in
theorem leAtOn_pure (w L F Nr Kd R T m : ℕ) : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    LeAtOn (ρ w) (ρ L) (ρ F) (ρ Nr) (ρ Kd) (ρ R) (ρ T) (ρ m)) :=
  ((PureDelta0.subset R T).and (bex w
    ((normGeOn_pure (w + 1) (L + 1) (F + 1) (Nr + 1) (Kd + 1) (T + 1) (m + 1) 0).and
    ((ball (w + 1) ((PureDelta0.mem 0 1).imp
      (normGeOn_pure (w + 2) (L + 2) (F + 2) (Nr + 2) (Kd + 2) (T + 2) (m + 2) 0).not)).and
    ((agreeOn_pure (w + 1) (L + 1) (R + 1) (T + 1) 0).and
      (normGeOn_pure (w + 1) (L + 1) (F + 1) (Nr + 1) (Kd + 1) (R + 1) (m + 1) 0)))))).of_iff
    fun _ ↦ Iff.rfl

open PureDelta0 in
/-- The test is a bounded formula. -/
theorem iTest_pure : PureDelta0 (iTest.{u}) :=
  (bex 2 (((PureDelta0.eq 0 5).or ((PureDelta0.mem 5 3).not.and (PureDelta0.isEmpty 0))).and
    (leAtOn_pure 3 6 7 8 9 1 2 0))).of_iff fun _ ↦ Iff.rfl

/-- The auxiliary parameters: the graphs of `LongGe`, `IsFst`, `NorGe`, `IsKid`. -/
noncomputable def iAux : ℕ → ZFSet.{u}
  | 0 => iPar 7
  | 1 => iPar 8
  | 2 => iPar 11
  | _ => iPar 12

theorem iAux_mem (N : Set ZFSet.{u}) [TransitiveModel N] (i : ℕ) : iAux.{u} i ∈ N := by
  rcases i with _ | _ | _ | i
  exacts [iPar_mem 7, iPar_mem 8, iPar_mem 11, iPar_mem 12]

/-! ### The meaning of the test -/

theorem normGeOn_st (X : Set (List ℕ)) (m K : ℕ) :
    NormGeOn ZFSet.omega (graph LongGe) (graph IsFst) (graph NorGe) (graph IsKid)
      (st X : ZFSet.{u}) (en m) (en K) ↔ pNorm.NormGe X m K := by
  unfold NormGeOn CappedNorm.NormGe
  rw [ball_st_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [exists_omega (α := List ℕ × Finset ℕ), CappedNorm.le_norAt_iff]
  simp only [forall_omega (α := List ℕ), mem_graph, en_mem_st]
  refine imp_congr (Iff.rfl : LongGe K s ↔ K ≤ s.length) ⟨?_, ?_⟩
  · rintro ⟨⟨s', F⟩, he, hN, hK⟩
    obtain rfl : s' = s := he
    exact ⟨F, hN, hK⟩
  · rintro ⟨F, hN, hK⟩
    exact ⟨(s, F), rfl, hN, hK⟩

theorem agreeOn_st (U T : Set (List ℕ)) (K : ℕ) :
    AgreeOn ZFSet.omega (graph LongGe) (st U : ZFSet.{u}) (st T) (en K) ↔
      CappedNorm.Agree U T K := by
  unfold AgreeOn CappedNorm.Agree
  rw [forall_omega (α := List ℕ)]
  refine forall_congr' fun s ↦ ?_
  rw [forall_omega (α := ℕ)]
  simp only [mem_graph, en_mem_st]
  refine imp_congr ⟨fun h ↦ ?_, fun h j hj hl ↦ ?_⟩ Iff.rfl
  · by_contra hlt
    have hmem : (en K : ZFSet.{u}) ∈ (en (K + 1) : ZFSet.{u}) :=
      (zfNat_mem_zfNat_iff K (K + 1)).mpr (Nat.lt_succ_self K)
    exact h (K + 1) hmem (show K + 1 ≤ s.length by omega)
  · have hKj : K < j := (zfNat_mem_zfNat_iff K j).mp hj
    have hjs : j ≤ s.length := hl
    omega

theorem leAtOn_st (U T : Set (List ℕ)) (hT : pNorm.IsCond T) (m : ℕ) :
    LeAtOn ZFSet.omega (graph LongGe) (graph IsFst) (graph NorGe) (graph IsKid)
      (st U : ZFSet.{u}) (st T) (en m) ↔ pNorm.LeN m U T := by
  unfold LeAtOn CappedNorm.LeN
  rw [st_subset_st_iff, exists_omega (α := ℕ)]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨K, hK, hmin, hag, hU⟩
    have hK' := (normGeOn_st T m K).mp hK
    have hmin' : ∀ j < K, ¬ pNorm.NormGe T m j := fun j hj h ↦
      hmin _ (en_mem_omega j) ((zfNat_mem_zfNat_iff j K).mpr hj) ((normGeOn_st T m j).mpr h)
    have hKe : K = pNorm.ell m T := CappedNorm.ell_eq_iff.mpr (Or.inl ⟨⟨K, hK'⟩, hK', hmin'⟩)
    rw [← hKe]
    exact ⟨(agreeOn_st U T K).mp hag, (normGeOn_st U m K).mp hU⟩
  · rintro ⟨hag, hU⟩
    refine ⟨pNorm.ell m T, (normGeOn_st T m _).mpr (hT.normGe_ell m), fun j hj hjK h ↦ ?_,
      (agreeOn_st U T _).mpr hag, (normGeOn_st U m _).mpr hU⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hj
    have hk : k < pNorm.ell m T := (zfNat_mem_zfNat_iff k _).mp hjK
    have hle := CappedNorm.ell_le ((normGeOn_st T m k).mp h)
    omega

/-- The test on codes of conditions is `≤ₙ`, with the level read by `de ℕ`. -/
theorem iTest_st (U T : Set (List ℕ)) (hT : pNorm.IsCond T) (n : ZFSet.{u}) :
    iTest (FinTree.treeParams iAux n (st U) (st T)) ↔ pNorm.LeN (de ℕ n) U T := by
  have key := leAtOn_st.{u} U T hT
  change (∃ m ∈ (ZFSet.omega : ZFSet.{u}), (m = n ∨ (n ∉ ZFSet.omega ∧ m = ∅)) ∧
    LeAtOn ZFSet.omega (graph LongGe) (graph IsFst) (graph NorGe) (graph IsKid) (st U) (st T)
      m) ↔ _
  by_cases hn : n ∈ (ZFSet.omega : ZFSet.{u})
  · obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    have hde : de ℕ (zfNat.{u} k) = k := nt_zfNat k
    rw [hde, ← key k]
    constructor
    · rintro ⟨m, -, hm | ⟨hn', -⟩, h⟩
      · subst hm
        exact h
      · exact absurd hn hn'
    · intro h
      exact ⟨_, hn, Or.inl rfl, h⟩
  · have hde : de ℕ n = 0 := nt_of_notMem hn
    rw [hde, ← key 0]
    constructor
    · rintro ⟨m, hm0, hm | ⟨-, hm⟩, h⟩
      · exact absurd (hm ▸ hm0) hn
      · subst hm
        exact h
    · intro h
      exact ⟨∅, zfNat_mem_omega 0, Or.inr ⟨hn, rfl⟩, h⟩

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- **The bounded test for the fusion orders** (`FinTreeIteration.test_iff`). -/
theorem iTest_iff {n R T : ZFSet.{u}} (hr : R ∈ (iterPoset N).P) (ht : T ∈ (iterPoset N).P) :
    iTest (FinTree.treeParams iAux n R T) ↔ IterLeAt N n R T := by
  obtain ⟨U, -, -, rfl⟩ := mem_iterPoset_P.mp hr
  obtain ⟨V, -, hV, rfl⟩ := mem_iterPoset_P.mp ht
  rw [iTest_st U V hV n]
  unfold IterLeAt
  rw [rd_st, rd_st]
  exact ⟨fun h ↦ ⟨hr, ht, h⟩, fun h ↦ h.2.2⟩

end E1154.CTM.Iterand

/-! ### The instance -/

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing

/-- **The paper's iterand as a `FinTreeIteration`**: the fusion of topology-by-example's tree
iterations (`FinTree.treeIterFusion`, `FinTree.treeIter_fusion_meet`, `FinTree.treeIter_schedule`)
applies to the iteration of the paper. -/
@[instance_reducible] noncomputable def iterFinTree : FinTree.FinTreeIteration.{u} where
  spec := iterSpec
  proper := iterSpec_allProper
  poset := iterPoset
  eval := iterSpec_eval
  leAt := IterLeAt
  le h := IterLeAt.le h
  refl h := iterLeAt_refl h _
  aux := iAux
  aux_mem := iAux_mem
  test := iTest
  pure := iTest_pure
  test_iff hr ht := iTest_iff hr ht
  fusion hs hf hd := iterLeAt_fusion hs hf hd
  narrowFin hT n hA ha := iterLeAt_narrowFin hT n hA ha

end E1154.CTM.Iterand
