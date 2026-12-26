/-
Parts adapted from DRMacIver/topology-by-example@bc1c08a
`Forcing/TreeIteration/FusionInternal.lean`, `Forcing/TreeIteration/FusionAssembly.lean`,
`Forcing/TreeIteration/FusionStage.lean` and `Forcing/TreeIteration/Fusion.lean`
(Copyright (c) 2026 David R. MacIver, Apache 2.0), through WP2's port
`E1154/CTM/FinTree/FusionInternal.lean`, `E1154/CTM/FinTree/FusionAssembly.lean`,
`E1154/CTM/FinTree/FusionStage.lean`, `E1154/CTM/FinTree/Fusion.lean`. Modified 2026 for
Javilop/erdos-1154-lean-full (WP3b).
-/
import E1154.CTM.TailRoundExists
import E1154.CTM.TailCone
import E1154.CTM.FinTree.Fusion

/-!
# The canonical fusion limit (WP3b, §5.3 step 3)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 "Fusion and tables", l. 737-812): the limit
of the fusion sequence has, at every coordinate, the intersection of the trees of the sequence.
WP2's port of topology-by-example's `treeIterFusion` gives some lower bound only; what the rounds
read about the trees of the sequence does not pass to an arbitrary lower bound. Here the value at
each coordinate is chosen to be forced equal to the intersection of the values of the sequence:

* `inter_fusion`: in a model, the intersection of a fusion sequence of codes is a condition and
  refines the sequence at every level (`CappedNorm.fusion`, as `iterLeAt_fusion`);
* `exists_interName`: one name of the stage's name set evaluates to the intersection of a family
  whenever that intersection is a condition (a separation name, replaced through
  `ForcedPosetData.B_full` at the top condition);
* `stage_inter`: at a coordinate, the values of the sequence form such a family below the common
  extensions of its prefixes;
* `GoodC`, `definable_goodC`: the coordinate values of topology-by-example's `Good` that are, in
  addition, forced equal to the intersection; definable over the ground model;
* `assemble_with`: topology-by-example's `assemble` with given coordinate values, recording them;
* `treeIterFusion_canon`: a lower bound of the sequence that keeps every active coordinate at
  every level from some round on (`TreeIterKeep`).

Search record (26 Dec 2026): topology-by-example's `TreeIteration` (`Fusion`, `FusionStage`,
`FusionInternal`, `FusionAssembly`, `FusionGood`) and WP2's port `E1154/CTM/FinTree` choose the
coordinate values by `lowerBound_name` and `choose`, with no control of the value beyond `≤`; the
intersection itself is used in WP2's `iterLeAt_fusion` (in one model). Reused as they are:
`good_of_name`, `mem_sequence_range`, `CSIter.support_countable`, `Singular.select_rel`,
`exists_sepName_omega`, `uniform_pure`, `coord_data`, `coord_le_trees`, `val_mem_iterP`,
`CappedNorm.fusion`. Copied and adapted: `assemble` (as `assemble_with`), the private
`definable_below`, `definable_good` (as `below_definable`, `good_definable`).
-/

universe u

namespace E1154.CTM.Iterand

noncomputable section

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

attribute [local instance] iterFinTree

/-- Closes an equality between two forcing statements whose arguments agree by unfolding. -/
local macro "env_eq" : tactic => `(tactic| (congr 1 <;> first
  | rfl
  | (funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl)))

/-! ### Intersections of codes -/

/-- The intersection of a family of codes, inside `ω`. -/
def InterW (W : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x ↦ ∀ t ∈ W, x ∈ t) ZFSet.omega

theorem mem_interW {W x : ZFSet.{u}} : x ∈ InterW W ↔ x ∈ ZFSet.omega ∧ ∀ t ∈ W, x ∈ t :=
  ZFSet.mem_sep

theorem interW_subset (W : ZFSet.{u}) : InterW W ⊆ ZFSet.omega :=
  fun _ hx ↦ (mem_interW.mp hx).1

/-- `v` is the intersection of `W` inside `w` (a bounded clause; `w` is `ω` below). -/
def IsInterW (v W w : ZFSet.{u}) : Prop :=
  (∀ y ∈ v, y ∈ w ∧ ∀ t ∈ W, y ∈ t) ∧ ∀ y ∈ w, (∀ t ∈ W, y ∈ t) → y ∈ v

theorem isInterW_iff {v W : ZFSet.{u}} : IsInterW v W ZFSet.omega ↔ v = InterW W := by
  constructor
  · rintro ⟨h1, h2⟩
    ext y
    rw [mem_interW]
    exact ⟨fun hy ↦ h1 y hy, fun hy ↦ h2 y hy.1 hy.2⟩
  · rintro rfl
    exact ⟨fun y hy ↦ mem_interW.mp hy, fun y hy h ↦ mem_interW.mpr ⟨hy, h⟩⟩

open PureDelta0 in
theorem isInterW_pure (v W w : ℕ) : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    IsInterW (ρ v) (ρ W) (ρ w)) :=
  ((ball v ((PureDelta0.mem 0 (w + 1)).and (ball (W + 1) (PureDelta0.mem 1 0)))).and
    (ball w ((ball (W + 1) (PureDelta0.mem 1 0)).imp (PureDelta0.mem 0 (v + 1))))).of_iff
    fun _ ↦ Iff.rfl

/-- The body of the canonical name: the intersection of `W` if it is a member of `QP`, and the
top `O` otherwise. -/
def InBody (x W QP O w : ZFSet.{u}) : Prop :=
  ((∃ v ∈ QP, IsInterW v W w) → ∀ t ∈ W, x ∈ t) ∧ (¬ (∃ v ∈ QP, IsInterW v W w) → x ∈ O)

open PureDelta0 in
theorem inBody_pure : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦
    InBody (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) :=
  (((bex 2 (isInterW_pure 0 2 5)).imp (ball 1 (PureDelta0.mem 1 0))).and
    ((bex 2 (isInterW_pure 0 2 5)).not.imp (PureDelta0.mem 0 3))).of_iff fun _ ↦ Iff.rfl

section Inter

variable {N : Set ZFSet.{u}} [TransitiveModel N]

theorem subset_of_le_iterP {x y : ZFSet.{u}} (h : (iterPoset N).Le x y) : x ⊆ y := by
  obtain ⟨U, -, -, rfl⟩ := mem_iterPoset_P.mp h.mem_left
  obtain ⟨T, -, -, rfl⟩ := mem_iterPoset_P.mp h.mem_right
  exact st_subset_st_iff.mpr (iterPoset_le_st.mp h).2.2.2.2

theorem le_of_subset_iterP {x y : ZFSet.{u}} (hx : x ∈ iterP N) (hy : y ∈ iterP N)
    (h : x ⊆ y) : (iterPoset N).Le x y := by
  obtain ⟨U, hU, hUc, rfl⟩ := mem_iterP.mp hx
  obtain ⟨T, hT, hTc, rfl⟩ := mem_iterP.mp hy
  exact iterPoset_le_st.mpr ⟨hU, hT, hUc, hTc, st_subset_st_iff.mp h⟩

/-- **Fusion by intersection.** A sequence of codes, defined from some index on, descending, and
a fusion sequence from `K` on, has its intersection as a condition which refines the sequence at
every level from `K` on. -/
theorem inter_fusion {W : ZFSet.{u}} (hW : W ∈ N) (t : ℕ → ZFSet.{u}) (D : ℕ → Prop) (K : ℕ)
    (hK : D K) (hD : ∀ n, D n → D (n + 1)) (hP : ∀ n, D n → t n ∈ iterP N)
    (hdesc : ∀ n, D n → t (n + 1) ⊆ t n)
    (hkeep : ∀ n, K ≤ n → IterLeAt N (zfNat n) (t (n + 1)) (t n))
    (hWt : ∀ x, x ∈ W ↔ ∃ n, D n ∧ x = t n) :
    InterW W ∈ iterP N ∧ (∀ n, K ≤ n → IterLeAt N (zfNat n) (InterW W) (t n)) ∧
      ∀ n, D n → (iterPoset N).Le (InterW W) (t n) := by
  have hde (k : ℕ) : de ℕ (zfNat.{u} k) = k := nt_zfNat k
  have hDle : ∀ n m, D n → n ≤ m → D m := by
    intro n m hn hnm
    induction m, hnm using Nat.le_induction with
    | base => exact hn
    | succ k _ ih => exact hD k ih
  have hchain : ∀ n m, D n → n ≤ m → t m ⊆ t n := by
    intro n m hn hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ h ↦ h
    | succ k hk ih => exact fun _ h ↦ ih (hdesc k (hDle n k hn hk) h)
  have hDK : ∀ m, D (max m K) := fun m ↦ hDle K _ hK (le_max_right _ _)
  have hc (m : ℕ) : pNorm.IsCond (rd (List ℕ) (t (max m K))) :=
    (rd_of_mem_iterP (hP _ (hDK m))).2.1
  have hle (m : ℕ) : pNorm.LeN m (rd (List ℕ) (t (max (m + 1) K)))
      (rd (List ℕ) (t (max m K))) := by
    rcases le_or_gt K m with hm | hm
    · have e1 : max (m + 1) K = m + 1 := by omega
      have e2 : max m K = m := by omega
      rw [e1, e2]
      have h := (hkeep m hm).2.2
      rw [hde m] at h
      exact h
    · have e1 : max (m + 1) K = K := by omega
      have e2 : max m K = K := by omega
      rw [e1, e2]
      exact CappedNorm.LeN.refl (rd_of_mem_iterP (hP K hK)).2.1 m
  obtain ⟨hqc, hq⟩ := CappedNorm.fusion (f := fun m ↦ rd (List ℕ) (t (max m K))) hc hle
  have hX : InterW W ∈ N := by
    unfold InterW
    exact sep_mem_of_definable
      ((Delta0Pred.ball_const (TransitiveModel.trans (M := N)) hW
        (Delta0Pred.mem TransitiveModel.nonempty 1 0)).toDefinable.of_iff fun _ _ ↦ Iff.rfl)
      omega_mem
  have hI : (⋂ m, rd (List ℕ) (t (max m K))) = rd (List ℕ) (InterW W) := by
    ext a
    simp only [Set.mem_iInter, rd, Set.mem_setOf_eq, Set.mem_ofPred_eq, InterW, ZFSet.mem_sep,
      en_mem_omega, true_and]
    constructor
    · intro h x hx
      obtain ⟨n, hn, rfl⟩ := (hWt x).mp hx
      exact hchain n (max n K) hn (le_max_left _ _) (h n)
    · intro h m
      exact h _ ((hWt _).mpr ⟨max m K, hDK m, rfl⟩)
  have hreal : Real N (rd (List ℕ) (InterW W)) := real_rd hX
  have hcond : pNorm.IsCond (rd (List ℕ) (InterW W)) := by
    rw [← hI]
    exact hqc
  have hTP : InterW W ∈ iterP N :=
    mem_iterP.mpr ⟨_, hreal, hcond, (st_rd_eq (interW_subset W)).symm⟩
  refine ⟨hTP, fun n hn ↦ ⟨hTP, hP n (hDle K n hK hn), ?_⟩, fun n hn ↦
    le_of_subset_iterP hTP (hP n hn) fun x hx ↦ (mem_interW.mp hx).2 _
      ((hWt _).mpr ⟨n, hn, rfl⟩)⟩
  have h : pNorm.LeN n (⋂ m, rd (List ℕ) (t (max m K))) (rd (List ℕ) (t (max n K))) := hq n
  rw [hI, max_eq_left hn] at h
  rw [hde n]
  exact h

end Inter

/-! ### The canonical name of an intersection -/

/-- **The canonical intersection name.** For a name `Ω` of `P_ξ`, a name of the stage's name set
evaluates to the intersection of the value of `Ω` whenever that intersection is a condition. -/
theorem exists_interName (M : CTM.{u}) {ξ Ω : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hΩM : Ω ∈ M.carrier) (hΩN : IsName (PreP M hξ).P Ω) :
    ∃ τ ∈ (csIterStageQ M (iterSpec M) hξ).B, ∀ G (hG : IsGeneric (PreP M hξ) G),
      InterW (val G Ω) ∈ (iterPoset (M.extend (PreP M hξ) hG).carrier).P →
        val G τ = InterW (val G Ω) := by
  have ht := M.model.trans
  have hw : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  let ν : ℕ → ZFSet.{u} := fun
    | 0 => Ω
    | 1 => (csIterStageQ M (iterSpec M) hξ).qP
    | 2 => (csIterStageQ M (iterSpec M) hξ).qOne
    | _ => check (PreP M hξ).one ZFSet.omega
  have hνM : ∀ i, ν i ∈ M.carrier := fun i ↦ by
    rcases i with _ | _ | _ | i
    exacts [hΩM, (csIterStageQ M (iterSpec M) hξ).Q_P_mem,
      (csIterStageQ M (iterSpec M) hξ).Q_one_mem, check_mem (PreP M hξ).one_mem hw]
  have hνN : ∀ i, IsName (PreP M hξ).P (ν i) := fun i ↦ by
    rcases i with _ | _ | _ | i
    exacts [hΩN, (csIterStageQ M (iterSpec M) hξ).Q_P_name,
      (csIterStageQ M (iterSpec M) hξ).Q_one_name, isName_check (PreP M hξ).one_mem_P _]
  obtain ⟨cN, hcM, hcN, hcv⟩ := exists_sepName_omega M (PreP M hξ) inBody_pure.{u} hνM hνN
  have hx : ∀ G (hG : IsGeneric (PreP M hξ) G) x, x ∈ val G cN ↔ x ∈ ZFSet.omega ∧
      InBody x (val G Ω) (iterPoset (M.extend (PreP M hξ) hG).carrier).P
        (st pNorm.Full) ZFSet.omega := by
    intro G hG x
    rw [hcv G hG x]
    change (x ∈ ZFSet.omega ∧ InBody x (val G Ω) (val G (csIterStageQ M (iterSpec M) hξ).qP)
      (val G (csIterStageQ M (iterSpec M) hξ).qOne)
      (val G (check (PreP M hξ).one ZFSet.omega))) ↔ _
    rw [val_check hG.one_mem, ← (csIterStageQ M (iterSpec M) hξ).eval_P hG,
      ← (csIterStageQ M (iterSpec M) hξ).eval_one hG, iterSpec_eval M hξ hG]
    rfl
  have hv1 : ∀ G (hG : IsGeneric (PreP M hξ) G),
      InterW (val G Ω) ∈ (iterPoset (M.extend (PreP M hξ) hG).carrier).P →
        val G cN = InterW (val G Ω) := by
    intro G hG hI
    have hc : ∃ v ∈ (iterPoset (M.extend (PreP M hξ) hG).carrier).P,
        IsInterW v (val G Ω) ZFSet.omega := ⟨_, hI, isInterW_iff.mpr rfl⟩
    ext x
    rw [hx G hG x, mem_interW]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.1 hc, fun h ↦ ⟨fun _ ↦ h, fun hn ↦ (hn hc).elim⟩⟩
  have hv2 : ∀ G (hG : IsGeneric (PreP M hξ) G),
      val G cN ∈ (iterPoset (M.extend (PreP M hξ) hG).carrier).P := by
    intro G hG
    by_cases hc : ∃ v ∈ (iterPoset (M.extend (PreP M hξ) hG).carrier).P,
        IsInterW v (val G Ω) ZFSet.omega
    · obtain ⟨v, hv, hvI⟩ := hc
      have hve := isInterW_iff.mp hvI
      subst hve
      rw [hv1 G hG hv]
      exact hv
    · have he : val G cN = st pNorm.Full := by
        ext x
        rw [hx G hG x]
        constructor
        · rintro ⟨-, -, h⟩
          exact h hc
        · intro h
          exact ⟨st_subset _ h, fun h' ↦ (hc h').elim, fun _ ↦ h⟩
      rw [he]
      exact (iterPoset (M.extend (PreP M hξ) hG).carrier).one_mem_P
  have hforce : ForcesMem (PreP M hξ) (PreP M hξ).one cN
      (csIterStageQ M (iterSpec M) hξ).qP := by
    refine (forcesMem_iff_forall_generic M (PreP M hξ) (PreP M hξ).one_mem_P hcM
      (csIterStageQ M (iterSpec M) hξ).Q_P_mem hcN
      (csIterStageQ M (iterSpec M) hξ).Q_P_name).mpr fun G hG _ ↦ ?_
    rw [← (csIterStageQ M (iterSpec M) hξ).eval_P hG, iterSpec_eval M hξ hG]
    exact hv2 G hG
  obtain ⟨τ, hτB, hτeq⟩ := (csIterStageQ M (iterSpec M) hξ).B_full _ (PreP M hξ).one_mem_P
    cN hcM hcN hforce
  have hτM : τ ∈ M.carrier := ht (csIterStageQ M (iterSpec M) hξ).B_mem hτB
  have hτN : IsName (PreP M hξ).P τ := (csIterStageQ M (iterSpec M) hξ).B_names _ hτB
  refine ⟨τ, hτB, fun G hG hI ↦ ?_⟩
  rw [(forcesEq_iff_forall_generic M (PreP M hξ) (PreP M hξ).one_mem_P hτM hcM hτN hcN).mp
    hτeq G hG hG.one_mem]
  exact hv1 G hG hI

/-! ### The values of a family at a coordinate, as one name -/

/-- `Ω` is the name `{(σ, ∅) | (ξ, σ) ∈ U}`. -/
def OmRel (U ξ Ω : ZFSet.{u}) : Prop :=
  (∀ z ∈ Ω, ∃ σ ∈ ran U, ZFSet.pair ξ σ ∈ U ∧ z = ZFSet.pair σ ∅) ∧
    ∀ σ ∈ ran U, ZFSet.pair ξ σ ∈ U → ZFSet.pair σ ∅ ∈ Ω

section OmRel

variable {V : Set ZFSet.{u}} [TransitiveModel V]

theorem exists_omRel {U ξ : ZFSet.{u}} (hU : U ∈ V) (hξ : ξ ∈ V) : ∃ Ω ∈ V, OmRel U ξ Ω := by
  have ht := TransitiveModel.trans (M := V)
  have hn := TransitiveModel.nonempty (M := V)
  have hA : ZFSet.sep (fun σ ↦ ZFSet.pair ξ σ ∈ U) (ran U) ∈ V := sep_mem_of_definable
    ((((Delta0Pred.pair_mem_const ht hn hU 0 1).spec hξ).toDefinable).of_iff fun _ _ ↦ Iff.rfl)
    (ran_mem hU)
  refine ⟨(ZFSet.sep (fun σ ↦ ZFSet.pair ξ σ ∈ U) (ran U)).prod {∅},
    prod_mem hA (singleton_mem (empty_mem V)), ?_, ?_⟩
  · intro z hz
    obtain ⟨σ, hσ, e, he, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨hσU, hξσ⟩ := ZFSet.mem_sep.mp hσ
    exact ⟨σ, hσU, hξσ, by rw [ZFSet.mem_singleton.mp he]⟩
  · intro σ hσ h
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_sep.mpr ⟨hσ, h⟩, ZFSet.mem_singleton.mpr rfl⟩

theorem definable_omRel {U : ZFSet.{u}} (hU : U ∈ V) :
    DefinablePred V (fun ρ ↦ OmRel U (ρ 0) (ρ 1)) := by
  have ht := TransitiveModel.trans (M := V)
  have hn := TransitiveModel.nonempty (M := V)
  have h0 := empty_mem V
  have hrU := ran_mem hU
  have p1 := Delta0Pred.ball ht 1 (Delta0Pred.bex_const ht hrU
    ((Delta0Pred.pair_mem_const ht hn hU 2 0).and ((Delta0Pred.isPair ht hn 1 0 2).spec h0)))
  have p2 := Delta0Pred.ball_const ht hrU
    ((Delta0Pred.pair_mem_const ht hn hU 1 0).imp ((Delta0Pred.pair_mem ht hn 1 0 3).spec h0))
  exact (p1.and p2).toDefinable.of_iff fun _ _ ↦ Iff.rfl

end OmRel

theorem mem_val_omRel {U ξ Ω x : ZFSet.{u}} {G : Set ZFSet.{u}} (hΩ : OmRel U ξ Ω)
    (h0 : (∅ : ZFSet.{u}) ∈ G) : x ∈ val G Ω ↔ ∃ σ, ZFSet.pair ξ σ ∈ U ∧ val G σ = x := by
  rw [mem_val]
  constructor
  · rintro ⟨σ, p, hσp, -, rfl⟩
    obtain ⟨σ', -, hξσ', he⟩ := hΩ.1 _ hσp
    obtain ⟨rfl, -⟩ := ZFSet.pair_inj.mp he
    exact ⟨σ, hξσ', rfl⟩
  · rintro ⟨σ, hξσ, rfl⟩
    exact ⟨σ, ∅, hΩ.2 σ (mem_ran.mpr ⟨ξ, hξσ⟩) hξσ, h0, rfl⟩

theorem isName_omRel {P U ξ Ω : ZFSet.{u}} (hΩ : OmRel U ξ Ω) (h0 : (∅ : ZFSet.{u}) ∈ P)
    (hσ : ∀ σ, ZFSet.pair ξ σ ∈ U → IsName P σ) : IsName P Ω :=
  isName_iff.mpr fun z hz ↦ by
    obtain ⟨σ, -, hξσ, rfl⟩ := hΩ.1 z hz
    exact ⟨σ, ∅, rfl, h0, hσ σ hξσ⟩

theorem pair_mem_sUnion_ran {seq C ξ σ : ZFSet.{u}} (hF : ZFSet.IsFunc ZFSet.omega C seq)
    (hfun : ∀ p ∈ ran seq, IsFunction p) :
    ZFSet.pair ξ σ ∈ ZFSet.sUnion (ran seq) ↔
      ∃ n : ℕ, ξ ∈ dom (apply seq (zfNat n)) ∧ σ = apply (apply seq (zfNat n)) ξ := by
  constructor
  · intro h
    obtain ⟨p, hp, hξσ⟩ := ZFSet.mem_sUnion.mp h
    obtain ⟨n, rfl⟩ := (FinTree.TreeIterFusion.mem_sequence_range hF).mp hp
    exact ⟨n, mem_dom.mpr ⟨σ, hξσ⟩, (apply_eq_of_mem (hfun _ hp) hξσ).symm⟩
  · rintro ⟨n, hd, rfl⟩
    have hp := (FinTree.TreeIterFusion.mem_sequence_range hF).mpr ⟨n, rfl⟩
    exact ZFSet.mem_sUnion.mpr ⟨_, hp, pair_apply_mem (hfun _ hp) hd⟩

/-! ### The intersection at a coordinate of a fusion sequence -/

section Stage

variable (M : CTM.{u}) {α seq : ZFSet.{u}}
  (hα : α ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- In a generic extension by `P_ξ` through all prefixes of the sequence, the values at `ξ` of
the conditions of the sequence have a condition as intersection, which refines them, and refines
them at every level from the round at which `ξ` is kept on. -/
theorem stage_inter (hF : ZFSet.IsFunc ZFSet.omega (csIterPoset M (iterSpec M) hα).P seq)
    (hdesc : ∀ n ∈ ZFSet.omega, (csIterPoset M (iterSpec M) hα).Le
      (apply seq (insert n n)) (apply seq n))
    {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ) (hi : ξ ∈ dom (apply seq (zfNat i)))
    (Nk : ℕ) (hkeep : ∀ n ≥ Nk, TreeIterKeep M hξ (zfNat n)
      (apply seq (zfNat (n + 1))) (apply seq (zfNat n)))
    {Ω : ZFSet.{u}} (hΩ : OmRel (ZFSet.sUnion (ran seq)) ξ Ω) (hΩM : Ω ∈ M.carrier)
    {G : Set ZFSet.{u}} (hG : IsGeneric (PreP M hξ) G)
    (hres : ∀ p ∈ ran seq, restrict p ξ ∈ G) :
    InterW (val G Ω) ∈ (iterPoset (M.extend (PreP M hξ) hG).carrier).P ∧
      (∀ n, max i Nk ≤ n → IterLeAt (M.extend (PreP M hξ) hG).carrier (zfNat n)
        (InterW (val G Ω)) (val G (apply (apply seq (zfNat n)) ξ))) ∧
      ∀ p ∈ ran seq, ξ ∈ dom p → (iterPoset (M.extend (PreP M hξ) hG).carrier).Le
        (InterW (val G Ω)) (val G (apply p ξ)) := by
  have hs (n : ℕ) : apply seq (zfNat n) ∈ (csIterPoset M (iterSpec M) hα).P :=
    apply_mem_codomain hF (zfNat_mem_omega n)
  have hfun (p) (hp : p ∈ ran seq) : IsFunction p := by
    obtain ⟨n, rfl⟩ := (FinTree.TreeIterFusion.mem_sequence_range hF).mp hp
    exact ((mem_csIterP (iterSpec M) hα).mp (hs n)).2.1
  have hd1 (n : ℕ) : (csIterPoset M (iterSpec M) hα).Le (apply seq (zfNat (n + 1)))
      (apply seq (zfNat n)) := hdesc _ (zfNat_mem_omega n)
  have hle (m n : ℕ) (hmn : m ≤ n) : (csIterPoset M (iterSpec M) hα).Le (apply seq (zfNat n))
      (apply seq (zfNat m)) := by
    induction n, hmn using Nat.le_induction with
    | base => exact ForcingPoset.Le.refl (hs m)
    | succ k _ ih => exact (hd1 k).trans ih
  have hDs (n : ℕ) (hn : ξ ∈ dom (apply seq (zfNat n))) : ξ ∈ dom (apply seq (zfNat (n + 1))) :=
    ((csIterPoset_le_iff (iterSpec M) hα).mp (hd1 n)).2.2.1 hn
  have hGres (n : ℕ) : restrict (apply seq (zfNat n)) ξ ∈ G :=
    hres _ ((FinTree.TreeIterFusion.mem_sequence_range hF).mpr ⟨n, rfl⟩)
  have hΩN : IsName (PreP M hξ).P Ω := isName_omRel hΩ (PreP M hξ).one_mem_P fun σ hσ ↦ by
    obtain ⟨n, hn, rfl⟩ := (pair_mem_sUnion_ran hF hfun).mp hσ
    exact (coord_data M hα hξ (hs n) hn).2.2.1
  have hval (x : ZFSet.{u}) : x ∈ val G Ω ↔
      ∃ n, ξ ∈ dom (apply seq (zfNat n)) ∧ x = val G (apply (apply seq (zfNat n)) ξ) := by
    rw [mem_val_omRel hΩ hG.one_mem]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨n, hn, rfl⟩ := (pair_mem_sUnion_ran hF hfun).mp hσ
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, (pair_mem_sUnion_ran hF hfun).mpr ⟨n, hn, rfl⟩, rfl⟩
  have hWM : val G Ω ∈ (M.extend (PreP M hξ) hG).carrier := ⟨Ω, hΩM, hΩN, rfl⟩
  have hK : ξ ∈ dom (apply seq (zfNat (max i Nk))) :=
    ((csIterPoset_le_iff (iterSpec M) hα).mp (hle i _ (le_max_left _ _))).2.2.1 hi
  obtain ⟨hIP, hIk, hIle⟩ := inter_fusion hWM (fun n ↦ val G (apply (apply seq (zfNat n)) ξ))
    (fun n ↦ ξ ∈ dom (apply seq (zfNat n))) (max i Nk) hK hDs
    (fun n hn ↦ val_mem_iterP hα hξ (hs n) hn hG (hGres n))
    (fun n hn ↦ by
      obtain ⟨U, T, -, -, hU, hT, hUT⟩ := coord_le_trees M hα (hd1 n) hξ hn hG (hGres (n + 1))
      show val G (apply (apply seq (zfNat (n + 1))) ξ) ⊆ val G (apply (apply seq (zfNat n)) ξ)
      rw [hU, hT]
      exact st_subset_st_iff.mpr hUT)
    (fun n hn ↦ by
      have h : IterLeAt (M.extend (PreP M hξ) hG).carrier (zfNat n)
          (val G (apply (apply seq (zfNat (n + 1))) ξ))
          (val G (apply (apply seq (zfNat n)) ξ)) :=
        hkeep n (le_trans (le_max_right _ _) hn) G hG (hGres (n + 1))
      exact h)
    hval
  refine ⟨hIP, hIk, fun p hp hξp ↦ ?_⟩
  obtain ⟨n, rfl⟩ := (FinTree.TreeIterFusion.mem_sequence_range hF).mp hp
  exact hIle n hξp

end Stage

/-! ### Coordinate values forced to be the intersection -/

/-- The environment of the canonical clause: the value, the family, `ω`. -/
def cEnv (τ Ω : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => τ
  | 1 => Ω
  | _ => check ∅ ZFSet.omega

private def cMap : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | _ => 0

/-- A coordinate value which is good (topology-by-example's `Good`) and forced, below every
common extension of the prefixes, to be the intersection of the values of the family. -/
def GoodC (M : CTM.{u}) (P : ForcingPoset M.carrier) (φ : ZFFormula) (R ξ τ : ZFSet.{u}) :
    Prop :=
  FinTree.TreeIterFusion.Good P R ξ τ ∧ ∃ Ω ∈ M.carrier, OmRel (ZFSet.sUnion R) ξ Ω ∧
    ∀ r ∈ P.P, r = restrict r ξ → FinTree.TreeIterFusion.Below P R ξ r →
      Forces P φ r (cEnv τ Ω)

section Choice

variable {V : Set ZFSet.{u}} [TransitiveModel V]

private theorem below_definable (P : ForcingPoset V) {R : ZFSet.{u}} (hR : R ∈ V)
    (i j : ℕ) : DefinablePred V (fun ρ ↦ FinTree.TreeIterFusion.Below P R (ρ i) (ρ j)) := by
  have ht := TransitiveModel.trans (M := V)
  have hn := TransitiveModel.nonempty (M := V)
  have h := DefinablePred.ball_const ht hR
    (DefinablePred.ex ((Delta0Pred.isRestrict ht hn 1 (i + 2) 0).toDefinable.and
      (P.delta0_le (j + 2) 0).toDefinable))
  refine h.of_iff fun ρ hρ ↦ ?_
  simp only [envCons_zero, envCons_succ]
  refine ⟨fun hex p hp ↦ ?_, fun h p hp ↦
    ⟨_, restrict_mem (ht hR hp) (hρ i), rfl, h p hp⟩⟩
  obtain ⟨_, _, rfl, hle⟩ := hex p hp
  exact hle

private theorem good_definable (P : ForcingPoset V) {R : ZFSet.{u}} (hR : R ∈ V) :
    Definable2 V (FinTree.TreeIterFusion.Good P R) := by
  have ht := TransitiveModel.trans (M := V)
  have hn := TransitiveModel.nonempty (M := V)
  have h := DefinablePred.ball_const ht P.P_mem
    ((Delta0Pred.isRestrict ht hn 0 1 0).toDefinable.imp
      ((below_definable P hR 1 0).imp
        (DefinablePred.bex_const ht P.P_mem
          ((Delta0Pred.isRestrict ht hn 0 2 1).toDefinable.and
            ((Delta0Pred.pair_mem ht hn 2 3 0).toDefinable.and
              (DefinablePred.ex ((Delta0Pred.isSucc ht hn 3 0).toDefinable.and
                (below_definable P hR 0 1))))))))
  refine h.of_iff fun ρ hρ ↦ ?_
  simp only [envCons_zero, envCons_succ]
  refine ⟨fun hex r hr hres hb ↦ ?_, fun hg r hr hres hb ↦ ?_⟩
  · obtain ⟨u, hu, hru, hp, _, _, rfl, hu'⟩ := hex r hr hres hb
    exact ⟨u, hu, hru, hp, hu'⟩
  · obtain ⟨u, hu, hru, hp, hu'⟩ := hg r hr hres hb
    exact ⟨u, hu, hru, hp, _, TransitiveModel.insert_mem (hρ 0) (hρ 0), rfl, hu'⟩

end Choice

theorem definable_goodC (M : CTM.{u}) (P : ForcingPoset M.carrier) (φ : ZFFormula)
    {R : ZFSet.{u}} (hR : R ∈ M.carrier) : Definable2 M.carrier (GoodC M P φ R) := by
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have h0 := TransitiveModel.empty_mem M.carrier
  have hU : ZFSet.sUnion R ∈ M.carrier := TransitiveModel.sUnion_mem hR
  have hcω : check ∅ ZFSet.omega ∈ M.carrier := check_mem h0 TransitiveModel.omega_mem
  -- inside `Ω, r` and after `cω`: `cω, r, Ω, ξ, τ` at `0, …, 4`
  have hFor : DefinablePred M.carrier (fun ρ ↦ Forces P φ (ρ 0) (cEnv (ρ 3) (ρ 1))) :=
    ((definable_forces_map P φ cMap).spec hcω).of_iff fun _ _ ↦ Iff.of_eq (by env_eq)
  have h := (good_definable P hR).and (DefinablePred.ex
    (((definable_omRel hU).reindex fun | 0 => 1 | _ => 0).and
      (DefinablePred.ball_const ht P.P_mem ((Delta0Pred.isRestrict ht hn 0 2 0).toDefinable.imp
        ((below_definable P hR 2 0).imp hFor)))))
  exact h.of_iff fun _ _ ↦ Iff.rfl

/-! ### Assembly with given coordinate values -/

/-- topology-by-example's `assemble` (WP2's port), with the coordinate values given by a function
of the model, and recording them: the common extension has the given values, and its prefixes
are common extensions of the prefixes of the family. -/
theorem assemble_with {M : CTM.{u}} {κ : ZFSet.{u}} (S : CSIterSpec M κ)
    {α R f : ZFSet.{u}} (hα : α ∈ insert κ κ) (hRM : R ∈ M.carrier)
    (hR : R ⊆ (csIterPoset M S hα).P) (hc : IsCountableIn M.carrier (dom (ZFSet.sUnion R)))
    (hfM : f ∈ M.carrier) (hF : IsFunction f) (hd : dom f = dom (ZFSet.sUnion R))
    (hgood : ∀ ξ ∈ dom (ZFSet.sUnion R),
      FinTree.TreeIterFusion.Good (csIterPoset M S hα) R ξ (apply f ξ)) :
    ∃ q ∈ (csIterPoset M S hα).P, dom q = dom (ZFSet.sUnion R) ∧
      (∀ p ∈ R, (csIterPoset M S hα).Le q p) ∧
      ∀ ξ ∈ dom (ZFSet.sUnion R), apply q ξ = apply f ξ ∧
        restrict q ξ ∈ (csIterPoset M S hα).P ∧
        FinTree.TreeIterFusion.Below (csIterPoset M S hα) R ξ (restrict q ξ) := by
  let D := dom (ZFSet.sUnion R)
  let P := csIterPoset M S hα
  have hDM : D ∈ M.carrier := dom_mem (TransitiveModel.sUnion_mem hRM)
  have hsub (p) (hp : p ∈ R) : dom p ⊆ D := by
    intro ξ hξ
    obtain ⟨τ, hτ⟩ := mem_dom.mp hξ
    exact mem_dom.mpr ⟨τ, ZFSet.mem_sUnion.mpr ⟨p, hp, hτ⟩⟩
  have hDα : D ⊆ α := by
    intro ξ hξ
    obtain ⟨τ, hτ⟩ := mem_dom.mp hξ
    obtain ⟨p, hp, hpr⟩ := ZFSet.mem_sUnion.mp hτ
    exact ((mem_csIterP S hα).mp (hR hp)).2.2.1 (mem_dom.mpr ⟨τ, hpr⟩)
  have hprefix (β : ZFSet.{u}) (hβ : β ∈ insert κ κ) (hβα : β ⊆ α) :
      restrict f β ∈ P.P ∧ FinTree.TreeIterFusion.Below P R β (restrict f β) := by
    induction β using ZFSet.inductionOn with
    | h β ih =>
      have hβo := csIter_isOrdinal S hβ
      have hu (ξ) (hξ : ξ ∈ β) (hξD : ξ ∈ D) : ∃ u ∈ P.P,
          restrict f ξ = restrict u ξ ∧ ZFSet.pair ξ (apply f ξ) ∈ u ∧
          FinTree.TreeIterFusion.Below P R (insert ξ ξ) u := by
        obtain ⟨hr, hb⟩ := ih ξ hξ (ZFSet.mem_insert_of_mem _ (csIter_subset_kappa S hβ hξ))
          (fun _ hx => hβα (hβo.isTransitive _ hξ hx))
        exact hgood ξ hξD _ hr (restrict_restrict_of_subset (fun _ h => h)).symm hb
      have hresM := restrict_mem hfM (csIter_mem_M S hβ)
      have hresD : dom (restrict f β) ⊆ D := by
        rw [dom_restrict, hd]
        exact fun _ h => (ZFSet.mem_inter.mp h).1
      have hresP : restrict f β ∈ P.P := by
        refine (mem_csIterP S hα).mpr ⟨hresM, isFunction_restrict hF,
          fun _ h => hDα (hresD h), isCountableIn_of_subset (dom_mem hresM) hDM hresD hc,
          fun ξ hξα hξ => ?_⟩
        have hξD := hresD hξ
        rw [dom_restrict] at hξ
        obtain ⟨hξq, hξβ⟩ := ZFSet.mem_inter.mp hξ
        obtain ⟨u, huP, heq, hpair, _⟩ := hu ξ hξβ hξD
        have huS := (mem_csIterP S hα).mp huP
        rw [apply_restrict hF hξq hξβ, restrict_restrict_of_subset (hβo.isTransitive _ hξβ), heq,
          ← apply_eq_of_mem huS.2.1 hpair]
        exact huS.2.2.2.2 ξ hξα (mem_dom.mpr ⟨_, hpair⟩)
      refine ⟨hresP, fun p hp => ?_⟩
      have hpP := (csIter_le_restrict_self S hβ hα hβα (hR hp)).mem_right
      refine (csIterPoset_le_iff S hα).mpr
        ⟨hresP, hpP, fun ξ hξ => ?_, fun ξ hξα hξ => ?_⟩
      · rw [dom_restrict] at hξ
        obtain ⟨hξp, hξβ⟩ := ZFSet.mem_inter.mp hξ
        rw [dom_restrict, hd]
        exact ZFSet.mem_inter.mpr ⟨hsub p hp hξp, hξβ⟩
      · rw [dom_restrict] at hξ
        obtain ⟨hξp, hξβ⟩ := ZFSet.mem_inter.mp hξ
        have hξD := hsub p hp hξp
        have hξq : ξ ∈ dom f := hd.symm ▸ hξD
        obtain ⟨u, huP, heq, hpair, hb⟩ := hu ξ hξβ hξD
        have hpF := ((mem_csIterP S hα).mp (hR hp)).2.1
        have huF := ((mem_csIterP S hα).mp huP).2.1
        have hξs : ξ ∈ insert ξ ξ := ZFSet.mem_insert _ _
        have hle := ((csIterPoset_le_iff S hα).mp (hb p hp)).2.2.2 ξ hξα
          (by rw [dom_restrict]; exact ZFSet.mem_inter.mpr ⟨hξp, hξs⟩)
        rw [apply_restrict hpF hξp hξs] at hle
        rw [apply_restrict hpF hξp hξβ, apply_restrict hF hξq hξβ,
          restrict_restrict_of_subset (hβo.isTransitive _ hξβ), heq,
          ← apply_eq_of_mem huF hpair]
        exact hle
  obtain ⟨hP, hb⟩ := hprefix α hα (fun _ h => h)
  refine ⟨_, hP, ?_, fun p hp => ?_, fun ξ hξD => ?_⟩
  · rw [dom_restrict, hd]
    ext ξ
    rw [ZFSet.mem_inter]
    exact ⟨fun h => h.1, fun h => ⟨h, hDα h⟩⟩
  · have heq : restrict p α = p := by
      ext z
      rw [mem_restrict]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      obtain ⟨ξ, τ, rfl⟩ := ((mem_csIterP S hα).mp (hR hp)).2.1.1 z h
      exact ⟨ξ, hDα (hsub p hp (mem_dom.mpr ⟨τ, h⟩)), τ, rfl⟩
    simpa only [heq] using hb p hp
  · have hξα := hDα hξD
    have hξsub : ξ ⊆ α := (csIter_isOrdinal S hα).isTransitive _ hξα
    have hξκ : ξ ∈ insert κ κ := ZFSet.mem_insert_of_mem _ (csIter_subset_kappa S hα hξα)
    obtain ⟨hr, hbr⟩ := hprefix ξ hξκ hξsub
    have hξf : ξ ∈ dom f := hd.symm ▸ hξD
    refine ⟨apply_restrict hF hξf hξα, ?_, ?_⟩
    · rw [restrict_restrict_of_subset hξsub]
      exact hr
    · rw [restrict_restrict_of_subset hξsub]
      exact hbr

/-! ### The canonical fusion limit -/

/-- **Canonical fusion.** A descending internal sequence in which every active coordinate is
eventually kept has a lower bound, with the union of the supports as support, which keeps every
active coordinate at every level from some round on. (At each coordinate the lower bound has
the intersection of the trees of the sequence.) -/
theorem treeIterFusion_canon (M : CTM.{u}) {α seq : ZFSet.{u}}
    (hα : α ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)) (hM : seq ∈ M.carrier)
    (hF : ZFSet.IsFunc ZFSet.omega (csIterPoset M (iterSpec M) hα).P seq)
    (hdesc : ∀ n ∈ ZFSet.omega, (csIterPoset M (iterSpec M) hα).Le
      (apply seq (insert n n)) (apply seq n))
    (hkeep : ∀ ξ (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ), ξ ∈ dom (apply seq (zfNat i)) →
      ∃ N : ℕ, ∀ n ≥ N, TreeIterKeep M hξ (zfNat n)
        (apply seq (zfNat (n + 1))) (apply seq (zfNat n))) :
    ∃ q ∈ (csIterPoset M (iterSpec M) hα).P, dom q = dom (ZFSet.sUnion (ran seq)) ∧
      (∀ n ∈ ZFSet.omega, (csIterPoset M (iterSpec M) hα).Le q (apply seq n)) ∧
      ∀ ξ (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ), ξ ∈ dom (apply seq (zfNat i)) →
        ∃ N : ℕ, ∀ n ≥ N, TreeIterKeep M hξ (zfNat n) q (apply seq (zfNat n)) := by
  obtain ⟨φ, hφ⟩ := uniform_pure (M := M) (iterSpec M) (isInterW_pure.{u} 0 1 2)
  have ht := M.model.trans
  have h0 := TransitiveModel.empty_mem M.carrier
  have hR : ran seq ⊆ (csIterPoset M (iterSpec M) hα).P := by
    intro p hp
    obtain ⟨i, rfl⟩ := (FinTree.TreeIterFusion.mem_sequence_range hF).mp hp
    exact apply_mem_codomain hF (zfNat_mem_omega i)
  have hRM : ran seq ∈ M.carrier := ran_mem hM
  have hUM : ZFSet.sUnion (ran seq) ∈ M.carrier := TransitiveModel.sUnion_mem hRM
  have hc := CSIter.support_countable hM hF
    (fun p hp => ((mem_csIterP (iterSpec M) hα).mp (hR hp)).2.2.2.1)
  have hfun (p) (hp : p ∈ ran seq) : IsFunction p := ((mem_csIterP (iterSpec M) hα).mp (hR hp)).2.1
  have hαo := csIter_isOrdinal (iterSpec M) hα
  -- the names of the values of the sequence
  have hnames (ξ) (hξ : ξ ∈ aleph2In M.carrier) (σ) (hσ : ZFSet.pair ξ σ ∈ ZFSet.sUnion (ran seq)) :
      IsName (PreP M hξ).P σ := by
    obtain ⟨n, hn, rfl⟩ := (pair_mem_sUnion_ran hF hfun).mp hσ
    exact (coord_data M hα hξ (apply_mem_codomain hF (zfNat_mem_omega n)) hn).2.2.1
  -- the environment of the canonical clause
  have hEnv (ξ) (hξ : ξ ∈ aleph2In M.carrier) {τ Ω : ZFSet.{u}} (hτM : τ ∈ M.carrier)
      (hτN : IsName (PreP M hξ).P τ) (hΩM : Ω ∈ M.carrier) (hΩN : IsName (PreP M hξ).P Ω) :
      (∀ j, cEnv τ Ω j ∈ M.carrier) ∧ ∀ j, IsName (PreP M hξ).P (cEnv τ Ω j) := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rcases j with _ | _ | j
      exacts [hτM, hΩM, check_mem h0 TransitiveModel.omega_mem]
    · rcases j with _ | _ | j
      exacts [hτN, hΩN, isName_check (PreP M hξ).one_mem_P _]
  -- below a common extension of the prefixes, the generic filters contain all prefixes
  have hgen (ξ) (hξ : ξ ∈ aleph2In M.carrier) (hξα : ξ ∈ α) {r : ZFSet.{u}}
      (hr : r ∈ (PreP M hξ).P)
      (hb : FinTree.TreeIterFusion.Below (csIterPoset M (iterSpec M) hα) (ran seq) ξ r)
      {G : Set ZFSet.{u}} (hG : IsGeneric (PreP M hξ) G) (hrG : r ∈ G) :
      ∀ p ∈ ran seq, restrict p ξ ∈ G := by
    intro p hp
    have hξ' := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
    have hpP : restrict p ξ ∈ (PreP M hξ).P :=
      csIterP_restrict_mem (iterSpec M) ((iterSpec M).κ_ord.mem hξ)
        (csIter_mem_M (iterSpec M) hξ') (csIter_mem_M (iterSpec M) hα) (hR hp)
    exact hG.upward hrG hpP ((csIter_le_iff_of_mem (iterSpec M) hξ' hα
      (hαo.isTransitive _ hξα) hr hpP).mp (hb p hp))
  -- every coordinate of the support has a canonical good value
  have hex (ξ) (hξD : ξ ∈ dom (ZFSet.sUnion (ran seq))) :
      ∃ τ ∈ insert (∅ : ZFSet.{u}) (ran (ZFSet.sUnion (csIterPoset M (iterSpec M) hα).P)),
        GoodC M (csIterPoset M (iterSpec M) hα) φ (ran seq) ξ τ := by
    obtain ⟨σ₀, hσ₀⟩ := mem_dom.mp hξD
    obtain ⟨p₀, hp₀, hpr₀⟩ := ZFSet.mem_sUnion.mp hσ₀
    have hξα := ((mem_csIterP (iterSpec M) hα).mp (hR hp₀)).2.2.1 (mem_dom.mpr ⟨σ₀, hpr₀⟩)
    have hξ := csIter_subset_kappa (iterSpec M) hα hξα
    obtain ⟨i, rfl⟩ := (FinTree.TreeIterFusion.mem_sequence_range hF).mp hp₀
    have hi : ξ ∈ dom (apply seq (zfNat i)) := mem_dom.mpr ⟨_, hpr₀⟩
    obtain ⟨Nk, hNk⟩ := hkeep ξ hξ i hi
    obtain ⟨Ω, hΩM, hΩ⟩ := exists_omRel hUM (ht (csIter_mem_M (iterSpec M) hα) hξα)
    have hΩN : IsName (PreP M hξ).P Ω :=
      isName_omRel hΩ (PreP M hξ).one_mem_P (hnames ξ hξ)
    obtain ⟨τ, hτB, hτv⟩ := exists_interName M hξ hΩM hΩN
    have hτM := ht (csIterStageQ M (iterSpec M) hξ).B_mem hτB
    have hτN := (csIterStageQ M (iterSpec M) hξ).B_names _ hτB
    have hgood : FinTree.TreeIterFusion.Good (csIterPoset M (iterSpec M) hα) (ran seq) ξ τ := by
      refine FinTree.TreeIterFusion.good_of_name (iterSpec M) hα hξα hR hξ hτB
        fun G hG hres ↦ ?_
      obtain ⟨hIP, -, hIle⟩ := stage_inter M hα hF hdesc hξ i hi Nk hNk hΩ hΩM hG hres
      rw [iterSpec_eval M hξ hG, hτv G hG hIP]
      exact ⟨hIP, hIle⟩
    have hcanon : ∀ r ∈ (csIterPoset M (iterSpec M) hα).P, r = restrict r ξ →
        FinTree.TreeIterFusion.Below (csIterPoset M (iterSpec M) hα) (ran seq) ξ r →
        Forces (csIterPoset M (iterSpec M) hα) φ r (cEnv τ Ω) := by
      intro r hr hres hb
      have hξ' := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
      have hrξ : r ∈ (PreP M hξ).P := by
        rw [hres]
        exact csIterP_restrict_mem (iterSpec M) ((iterSpec M).κ_ord.mem hξ)
          (csIter_mem_M (iterSpec M) hξ') (csIter_mem_M (iterSpec M) hα) hr
      obtain ⟨hEM, hEN⟩ := hEnv ξ hξ hτM hτN hΩM hΩN
      refine (hφ hξ' hα (hαo.isTransitive _ hξα) hrξ hEM hEN).mpr fun G hG hrG ↦ ?_
      obtain ⟨hIP, -, -⟩ := stage_inter M hα hF hdesc hξ i hi Nk hNk hΩ hΩM hG
        (hgen ξ hξ hξα hrξ hb hG hrG)
      show IsInterW (val G τ) (val G Ω) (val G (check ∅ ZFSet.omega))
      rw [val_check (show (∅ : ZFSet.{u}) ∈ G from hG.one_mem), hτv G hG hIP]
      exact isInterW_iff.mpr rfl
    by_cases hB : ∃ r ∈ (csIterPoset M (iterSpec M) hα).P, r = restrict r ξ ∧
        FinTree.TreeIterFusion.Below (csIterPoset M (iterSpec M) hα) (ran seq) ξ r
    · obtain ⟨r, hr, hres, hb⟩ := hB
      obtain ⟨u, hu, -, hp, -⟩ := hgood r hr hres hb
      exact ⟨τ, ZFSet.mem_insert_of_mem _ (mem_ran.mpr ⟨_, ZFSet.mem_sUnion.mpr ⟨u, hu, hp⟩⟩),
        hgood, Ω, hΩM, hΩ, hcanon⟩
    · exact ⟨∅, ZFSet.mem_insert _ _, fun r hr hres hb ↦ (hB ⟨r, hr, hres, hb⟩).elim, Ω, hΩM,
        hΩ, fun r hr hres hb ↦ (hB ⟨r, hr, hres, hb⟩).elim⟩
  have hDM : dom (ZFSet.sUnion (ran seq)) ∈ M.carrier := dom_mem hUM
  have hY : insert (∅ : ZFSet.{u}) (ran (ZFSet.sUnion (csIterPoset M (iterSpec M) hα).P)) ∈
      M.carrier := TransitiveModel.insert_mem h0
    (ran_mem (TransitiveModel.sUnion_mem (csIterPoset M (iterSpec M) hα).P_mem))
  obtain ⟨f, hfM, hfF, hfg⟩ := Singular.select_rel hDM hY
    (definable_goodC M (csIterPoset M (iterSpec M) hα) φ hRM) hex
  have hfF' := isFunction_of_isFunc hfF
  have hfd := dom_eq_of_isFunc hfF
  have hfgood (ξ) (hξ : ξ ∈ dom (ZFSet.sUnion (ran seq))) :
      GoodC M (csIterPoset M (iterSpec M) hα) φ (ran seq) ξ (apply f ξ) :=
    hfg ξ _ (pair_apply_mem hfF' (hfd.symm ▸ hξ))
  obtain ⟨q, hq, hqd, hqle, hqf⟩ := assemble_with (iterSpec M) hα hRM hR hc hfM hfF' hfd
    (fun ξ hξ ↦ (hfgood ξ hξ).1)
  refine ⟨q, hq, hqd, fun n hn ↦ hqle _ (mem_ran.mpr ⟨_, pair_apply_mem
    (isFunction_of_isFunc hF) ((dom_eq_of_isFunc hF).symm ▸ hn)⟩), fun ξ hξ i hi ↦ ?_⟩
  have hsi := (FinTree.TreeIterFusion.mem_sequence_range hF).mpr ⟨i, rfl⟩
  have hξD : ξ ∈ dom (ZFSet.sUnion (ran seq)) :=
    mem_dom.mpr ⟨_, ZFSet.mem_sUnion.mpr ⟨_, hsi, pair_apply_mem (hfun _ hsi) hi⟩⟩
  obtain ⟨Nk, hNk⟩ := hkeep ξ hξ i hi
  obtain ⟨happ, hrP, hbq⟩ := hqf ξ hξD
  obtain ⟨-, Ω, hΩM, hΩ, hforce⟩ := hfgood ξ hξD
  have hqdξ : ξ ∈ dom q := hqd.symm ▸ hξD
  have hξα : ξ ∈ α := ((mem_csIterP (iterSpec M) hα).mp hq).2.2.1 hqdξ
  have hξ' := ZFSet.mem_insert_of_mem (aleph2In M.carrier) hξ
  have hF' := hforce _ hrP (restrict_restrict_of_subset (fun _ h ↦ h)).symm hbq
  obtain ⟨hrξ, hτM, hτN, -, -⟩ := coord_data M hα hξ hq hqdξ
  rw [happ] at hτM hτN
  have hΩN : IsName (PreP M hξ).P Ω := isName_omRel hΩ (PreP M hξ).one_mem_P (hnames ξ hξ)
  obtain ⟨hEM, hEN⟩ := hEnv ξ hξ hτM hτN hΩM hΩN
  refine ⟨max i Nk, fun n hn G hG hg ↦ ?_⟩
  have hall := (hφ hξ' hα (hαo.isTransitive _ hξα) hrξ hEM hEN).mp hF' G hG hg
  obtain ⟨-, hIk, -⟩ := stage_inter M hα hF hdesc hξ i hi Nk hNk hΩ hΩM hG
    (hgen ξ hξ hξα hrξ hbq hG hg)
  have he : val G (apply q ξ) = InterW (val G Ω) := by
    rw [happ]
    have h2 : IsInterW (val G (apply f ξ)) (val G Ω) (val G (check ∅ ZFSet.omega)) := hall
    rw [val_check (show (∅ : ZFSet.{u}) ∈ G from hG.one_mem)] at h2
    exact isInterW_iff.mp h2
  show IterLeAt (M.extend (PreP M hξ) hG).carrier (zfNat n) (val G (apply q ξ))
    (val G (apply (apply seq (zfNat n)) ξ))
  rw [he]
  exact hIk n hn

end

end E1154.CTM.Iterand
