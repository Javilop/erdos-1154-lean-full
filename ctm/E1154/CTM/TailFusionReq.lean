import E1154.CTM.TailRoundExists
import E1154.CTM.FinTree.ScheduleHistory

/-!
# The round requirement of the fusion for tables (WP3b, §5.3 step 3)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 "Fusion and tables", l. 737-812): in round `n`
of the fusion the bits of the named real and the trees at the coordinates protected from round
`n + 1` on are read up to height `n + 1` by finite ground tables, the coordinates protected at
round `n` stay activated, and the coordinates protected from round `n + 1` on that were not
protected before are activated at fresh heights, distinct from each other.

* `activated_unique`: a coordinate of a condition is activated at one height at most (one node
  at each level up to the height, then two successors at the height);
* `RoundReq`: the requirement of a round, a relation of the round level `n`, the condition `u` and
  history `h` before the round and the condition `q` and history `h'` after it; the protected
  coordinates are topology-by-example's `Marked`;
* `definable_roundReq`: it is definable over the ground model;
* `exists_roundReq`: it can be met while keeping the coordinates protected at round `n` at level
  `n` (WP2's `exists_round_inj` at level `n + 4`).

Search record (26 Dec 2026): WP2's `TailRound`, `TailRoundExists` (`exists_round_inj`,
`activated_of_keep`, `keep_mono`, `bitsRead_mono`) and `TailDefinable` (`definable_bitsRead`,
`definable_treeRead`, `definable_activated`) and topology-by-example's `ScheduleHistory`
(`Marked`, `marked_def`, `finite_marked`) are used as they are; WP2 has no uniqueness of the
activation height and no requirement that combines the readings with the schedule. New: the
statements below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller
open TopologyByExample.Forcing.FinTree.TreeIterSchedule

attribute [local instance] iterFinTree

/-! ### Heights of readings -/

theorem zfNat_subset_of_le {a b : ℕ} (hab : a ≤ b) : zfNat.{u} a ⊆ zfNat.{u} b :=
  zfNat_subset_iff.mpr hab

theorem heightLe_mono {a b : ℕ} (hab : a ≤ b) {y : ZFSet.{u}} (hy : HeightLe (zfNat.{u} a) y) :
    HeightLe (zfNat.{u} b) y := by
  obtain ⟨t, -, rfl⟩ := mem_st.mp hy.1
  obtain ⟨ht, hl⟩ := (heightLe_zfNat a t).mp hy
  exact (heightLe_zfNat b t).mpr ⟨ht, hl.trans hab⟩

theorem readsBy_mono (M : CTM.{u}) {P : ForcingPoset M.carrier} {c F tab : ZFSet.{u}}
    {V V' : Set ZFSet.{u} → ZFSet.{u} → Prop} (h : ReadsBy M P c F tab V)
    (hV : ∀ G x, V G x → V' G x) : ReadsBy M P c F tab V' :=
  ⟨h.1, fun G hG hc ↦ ⟨(h.2 G hG hc).1, fun f hf hb ↦ hV _ _ ((h.2 G hG hc).2 f hf hb)⟩⟩

theorem bitsRead_height (M : CTM.{u}) {β : ZFSet.{u}}
    {hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier)} {τ F q : ZFSet.{u}} {a b : ℕ}
    (hab : a ≤ b) (h : BitsRead M hβ τ (zfNat.{u} b) F q) : BitsRead M hβ τ (zfNat.{u} a) F q := by
  obtain ⟨tab, htab⟩ := h
  exact ⟨tab, readsBy_mono M htab fun G w hw k hk ↦ hw k (zfNat_subset_of_le hab hk)⟩

theorem treeRead_height (M : CTM.{u}) {ξ F q : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    {a b : ℕ} (hab : a ≤ b) (h : TreeRead M hξ (zfNat.{u} b) F q) :
    TreeRead M hξ (zfNat.{u} a) F q := by
  obtain ⟨hF, tab, htab⟩ := h
  exact ⟨hF, tab, readsBy_mono M htab fun G x hx y hy ↦ hx y (heightLe_mono hab hy)⟩

/-! ### One activation height -/

/-- A tree with one node at each level up to `b` and norms at least `4` from height `a` on has
`b ≤ a`: a node at height `a` has two successors. -/
theorem stem_le {T : Set (List ℕ)} (hT : pNorm.IsTree T) {a b : ℕ}
    (hone : ∀ s ∈ T, ∀ t ∈ T, s.length ≤ b → t.length ≤ b → s.length = t.length → s = t)
    (hnorm : pNorm.NormGe T 4 a) : b ≤ a := by
  by_contra hlt
  have hab : a < b := not_le.mp hlt
  obtain ⟨s, hs, hl⟩ := hT.exists_level a
  have h4 := hnorm s hs hl.ge
  have h2 : 2 ≤ pNorm.nor s.length (pNorm.succF T s) := le_trans (by norm_num) h4
  obtain ⟨o₁, h₁, o₂, h₂, hne⟩ := Finset.one_lt_card.mp (CappedNorm.two_le_card h2)
  have e := hone _ (CappedNorm.mem_succF.mp h₁).2 _ (CappedNorm.mem_succF.mp h₂).2
    (by rw [List.length_append, List.length_singleton]; omega)
    (by rw [List.length_append, List.length_singleton]; omega)
    (by simp)
  exact hne (by simpa using e)

theorem stem_unique {T : Set (List ℕ)} (hT : pNorm.IsTree T) {a b : ℕ}
    (ha : (∀ s ∈ T, ∀ t ∈ T, s.length ≤ a → t.length ≤ a → s.length = t.length → s = t) ∧
      pNorm.NormGe T 4 a)
    (hb : (∀ s ∈ T, ∀ t ∈ T, s.length ≤ b → t.length ≤ b → s.length = t.length → s = t) ∧
      pNorm.NormGe T 4 b) : a = b :=
  le_antisymm (stem_le hT ha.1 hb.2) (stem_le hT hb.1 ha.2)

section Round

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- **A coordinate is activated at one height at most.** -/
theorem activated_unique {ξ L L' q : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P) (ha : Activated M hξ L q)
    (ha' : Activated M hξ L' q) : L = L' := by
  obtain ⟨hL, hd, hst⟩ := ha
  obtain ⟨hL', -, hst'⟩ := ha'
  obtain ⟨hc, -⟩ := coord_data M hβ hξ hq hd
  obtain ⟨G, hG, hg⟩ := exists_generic M (PreP M hξ) hc
  obtain ⟨T, -, hT, hTe⟩ := mem_iterPoset_P.mp (val_mem_iterP hβ hξ hq hd hG hg)
  obtain ⟨a, rfl⟩ := mem_omega_iff.mp hL
  obtain ⟨b, rfl⟩ := mem_omega_iff.mp hL'
  have h1 := hst G hG hg
  have h2 := hst' G hG hg
  rw [hTe] at h1 h2
  rw [stem_unique hT.tree ((stemNormOn_st T a).mp h1) ((stemNormOn_st T b).mp h2)]

/-! ### The requirement of a round -/

/-- **The requirement of round `n`** (`u`, `h` before the round, `q`, `h'` after it, `s = n + 1`):
the first `n + 1` bits of `τ` are read below `q`, so are the trees at the coordinates marked by
`h'` at `n + 1` (by tables on finite sets of coordinates of `u`); the coordinates marked by `h` at
`n` keep their activation; the coordinates newly marked are activated in `q` at heights above the
activation heights in `u` of the old ones, and distinct from each other. -/
def RoundReq (τ n u h q h' : ZFSet.{u}) : Prop :=
  ∃ s ∈ M.carrier, s = insert n n ∧
    (∃ F ∈ M.carrier, (∀ x ∈ F, x ∈ dom u) ∧ IsFiniteIn M.carrier F ∧
      (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ IsName (csIterPoset M (iterSpec M) hβ).P τ ∧
        BitsRead M hβ τ s F q)) ∧
    (∀ ξ ∈ M.carrier, Marked h' s u ξ → ∃ F ∈ M.carrier, (∀ x ∈ F, x ∈ dom u) ∧
      IsFiniteIn M.carrier F ∧ (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ξ ∈ dom q ∧
        ∃ hξ : ξ ∈ aleph2In M.carrier, TreeRead M hξ s F q)) ∧
    (∀ ξ ∈ M.carrier, Marked h n u ξ → ∀ L ∈ M.carrier,
      (u ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ L u) →
      (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ L q)) ∧
    (∀ ξ ∈ M.carrier, Marked h' s u ξ → ¬ Marked h n u ξ → ∃ L ∈ M.carrier,
      (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ L q) ∧
      (∀ ξ' ∈ M.carrier, Marked h n u ξ' → ∀ L' ∈ M.carrier,
        (u ∈ (csIterPoset M (iterSpec M) hβ).P ∧
          ∃ hξ' : ξ' ∈ aleph2In M.carrier, Activated M hξ' L' u) → L' ∈ L) ∧
      (∀ ξ' ∈ M.carrier, Marked h' s u ξ' → ¬ Marked h n u ξ' →
        (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧
          ∃ hξ' : ξ' ∈ aleph2In M.carrier, Activated M hξ' L q) → ξ' = ξ))

/-- **The round requirement is definable**, in `n, u, h, q, h'` at `0, …, 4`. -/
theorem definable_roundReq {τ : ZFSet.{u}} (hτM : τ ∈ M.carrier) :
    DefinablePred M.carrier (fun ρ ↦ RoundReq M hβ τ (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have hMk := marked_def (N := M.carrier)
  have hfin : DefinablePred M.carrier (fun ρ ↦ IsFiniteIn M.carrier (ρ 0)) :=
    definable1_isFiniteIn
  have dBits := definable_bitsRead M hβ
  have dTree := definable_treeRead M hβ
  have dAct := definable_activated M hβ
  -- inside `s, F`: `F, s, n, u, h, q, h'` at `0, …, 6`
  have cB := DefinablePred.ex ((DefinablePred.ball ht 0
    (Delta0Pred.mem_dom ht hn 0 4).toDefinable).and
    (hfin.and ((dBits.reindex fun | 0 => 0 | 1 => 2 | 2 => 1 | _ => 6).spec hτM)))
  -- inside `s, ξ, F`: `F, ξ, s, n, u, h, q, h'` at `0, …, 7`
  have cC := DefinablePred.all ((hMk.reindex fun | 0 => 6 | 1 => 1 | 2 => 3 | _ => 0).imp
    (DefinablePred.ex ((DefinablePred.ball ht 0 (Delta0Pred.mem_dom ht hn 0 5).toDefinable).and
      (hfin.and (dTree.reindex fun | 0 => 1 | 1 => 2 | 2 => 0 | _ => 6)))))
  -- inside `s, ξ, L`: `L, ξ, s, n, u, h, q, h'` at `0, …, 7`
  have cD := DefinablePred.all ((hMk.reindex fun | 0 => 4 | 1 => 2 | 2 => 3 | _ => 0).imp
    (DefinablePred.all ((dAct.reindex fun | 0 => 1 | 1 => 0 | _ => 4).imp
      (dAct.reindex fun | 0 => 1 | 1 => 0 | _ => 6))))
  -- inside `s, ξ, L, ξ', L'`: `L', ξ', L, ξ, s, n, u, h, q, h'` at `0, …, 9`
  have cF := DefinablePred.all ((hMk.reindex fun | 0 => 6 | 1 => 4 | 2 => 5 | _ => 0).imp
    (DefinablePred.all ((dAct.reindex fun | 0 => 1 | 1 => 0 | _ => 6).imp
      (DefinablePred.mem hn 0 2))))
  -- inside `s, ξ, L, ξ'`: `ξ', L, ξ, s, n, u, h, q, h'` at `0, …, 8`
  have cI := DefinablePred.all ((hMk.reindex fun | 0 => 8 | 1 => 3 | 2 => 5 | _ => 0).imp
    ((hMk.reindex fun | 0 => 6 | 1 => 4 | 2 => 5 | _ => 0).not.imp
      ((dAct.reindex fun | 0 => 0 | 1 => 1 | _ => 7).imp (DefinablePred.eq hn 0 2))))
  have cE := DefinablePred.all ((hMk.reindex fun | 0 => 6 | 1 => 1 | 2 => 3 | _ => 0).imp
    ((hMk.reindex fun | 0 => 4 | 1 => 2 | 2 => 3 | _ => 0).not.imp
      (DefinablePred.ex ((dAct.reindex fun | 0 => 1 | 1 => 0 | _ => 6).and (cF.and cI)))))
  have h := DefinablePred.ex ((Delta0Pred.isSucc ht hn 1 0).toDefinable.and
    (cB.and (cC.and (cD.and cE))))
  exact h.of_iff fun _ _ ↦ Iff.rfl

/-- **A round can be met** while keeping the coordinates marked at round `n` at level `n`. -/
theorem exists_roundReq {τ : ZFSet.{u}} (hτM : τ ∈ M.carrier)
    (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ)
    (hbits : ∀ G, IsGeneric (csIterPoset M (iterSpec M) hβ) G → ∀ k ∈ ZFSet.omega.{u},
      ∃ b ∈ zfNat.{u} 2, ZFSet.pair k b ∈ val G τ)
    (n : ℕ) {u h h' : ZFSet.{u}} (hu : u ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hh : h ∈ finSeqs (rows M.carrier β)) (hh' : h' ∈ finSeqs (rows M.carrier β))
    (hrec : Records u h h') :
    ∃ q, (csIterPoset M (iterSpec M) hβ).Le q u ∧
      (∀ ξ (hξ : ξ ∈ aleph2In M.carrier), Marked h (zfNat n) u ξ →
        TreeIterKeep M hξ (zfNat n) q u) ∧ RoundReq M hβ τ (zfNat n) u h q h' := by
  classical
  have ht := M.model.trans
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hspec := (mem_csIterP (iterSpec M) hβ).mp hu
  have hs : dom u ⊆ β := hspec.2.2.1
  have hduM : dom u ∈ M.carrier :=
    dom_mem (ht (csIterPoset M (iterSpec M) hβ).P_mem hu)
  have hfo := finite_marked hs hh n
  have hfn := finite_marked hs hh' (n + 1)
  have hmo : ∀ ξ, ξ ∈ hfo.toFinset ↔ Marked h (zfNat n) u ξ := fun ξ ↦ hfo.mem_toFinset
  have hmn : ∀ ξ, ξ ∈ hfn.toFinset ↔ Marked h' (zfNat (n + 1)) u ξ := fun ξ ↦ hfn.mem_toFinset
  have hsub : hfo.toFinset ⊆ hfn.toFinset := by
    intro ξ hξ
    obtain ⟨hd, f, hf, k, hk, hfk⟩ := (hmo ξ).mp hξ
    exact (hmn ξ).mpr ⟨hd, f, hrec.1 hf, k, ZFSet.mem_insert_of_mem _ hk, hfk⟩
  have hdom : ∀ ξ ∈ hfn.toFinset, ξ ∈ dom u := fun ξ hξ ↦ ((hmn ξ).mp hξ).1
  -- the activation heights in `u`
  have hex : ∀ ξ, ∃ a : ℕ, ∀ (hξ : ξ ∈ aleph2In M.carrier) L, Activated M hξ L u →
      L = zfNat.{u} a := by
    intro ξ
    by_cases hx : ∃ a : ℕ, ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ (zfNat.{u} a) u
    · obtain ⟨a, hξ', ha'⟩ := hx
      exact ⟨a, fun hξ L ha ↦ activated_unique M hβ hξ hu ha ha'⟩
    · refine ⟨0, fun hξ L ha ↦ ?_⟩
      obtain ⟨a, rfl⟩ := mem_omega_iff.mp ha.1
      exact (hx ⟨a, hξ, ha⟩).elim
  choose hgt hgt_spec using hex
  have hlam : ∀ ξ ∈ hfo.toFinset, ∀ (hξ : ξ ∈ aleph2In M.carrier) L, Activated M hξ L u →
      ∀ b : ℕ, hfo.toFinset.sup hgt + 1 ≤ b → L ∈ zfNat.{u} b := by
    intro ξ hξF hξ L ha b hb
    rw [hgt_spec ξ hξ L ha]
    exact zfNat_mem_iff.mpr (lt_of_le_of_lt (Finset.le_sup hξF) (by omega))
  obtain ⟨q, hle, hkeep, hbitsR, htree, Lf, hact, hinj⟩ := exists_round_inj M hβ hτM hτ hu
    (fun G hG _ ↦ hbits G hG) (n + 4) hfo.toFinset hfn.toFinset hsub hdom
    (hfo.toFinset.sup hgt + 1)
  have hqP : q ∈ (csIterPoset M (iterSpec M) hβ).P := hle.mem_left
  have hdq : dom u ⊆ dom q := ((csIterPoset_le_iff (iterSpec M) hβ).mp hle).2.2.1
  have hfinZ : ∀ F : Finset ZFSet.{u}, (∀ x ∈ F, x ∈ dom u) →
      finZ F ∈ M.carrier ∧ (∀ x ∈ finZ F, x ∈ dom u) ∧ IsFiniteIn M.carrier (finZ F) := by
    intro F hF
    have hFM : finZ F ∈ M.carrier := finZ_mem fun x hx ↦ ht hduM (hF x hx)
    refine ⟨hFM, fun x hx ↦ hF x (mem_finZ.mp hx), CohenSymmetry.finite_in hFM ?_⟩
    exact F.finite_toSet.subset fun x hx ↦ Finset.mem_coe.mpr (mem_finZ.mp hx)
  refine ⟨q, hle, fun ξ hξ hm ↦ keep_mono hξ (by omega) (hkeep ξ hξ ((hmo ξ).mpr hm)),
    zfNat (n + 1), ht hω (zfNat_mem_omega _), rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hFM, hFd, hFf⟩ := hfinZ hfn.toFinset hdom
    exact ⟨_, hFM, hFd, hFf, hqP, hτ, bitsRead_height M (by omega) hbitsR⟩
  · intro ξ _ hm
    have hξ := coord_lt M hβ hu hm.1
    obtain ⟨hFM, hFd, hFf⟩ := hfinZ (hfn.toFinset.filter (· ∈ ξ))
      fun x hx ↦ hdom x (Finset.mem_filter.mp hx).1
    exact ⟨_, hFM, hFd, hFf, hqP, hdq hm.1, hξ,
      treeRead_height M hξ (by omega) (htree ξ hξ ((hmn ξ).mpr hm))⟩
  · rintro ξ - hm L - ⟨-, hξ, ha⟩
    exact ⟨hqP, hξ, activated_of_keep hβ hξ hle (by omega) (hkeep ξ hξ ((hmo ξ).mpr hm)) ha⟩
  · intro ξ _ hm hnm
    have hξ := coord_lt M hβ hu hm.1
    have hξn : ξ ∈ hfn.toFinset := (hmn ξ).mpr hm
    have hξo : ξ ∉ hfo.toFinset := fun h ↦ hnm ((hmo ξ).mp h)
    obtain ⟨hlamξ, haξ⟩ := hact ξ hξ hξn hξo
    refine ⟨zfNat (Lf ξ), ht hω (zfNat_mem_omega _), ⟨hqP, hξ, haξ⟩, ?_, ?_⟩
    · rintro ξ' - hm' L' - ⟨-, hξ', ha'⟩
      exact hlam ξ' ((hmo ξ').mpr hm') hξ' L' ha' (Lf ξ) hlamξ
    · rintro ξ' - hm' hnm' ⟨-, hξ', ha'⟩
      have hξ'n : ξ' ∈ hfn.toFinset := (hmn ξ').mpr hm'
      have hξ'o : ξ' ∉ hfo.toFinset := fun h ↦ hnm' ((hmo ξ').mp h)
      have e := activated_unique M hβ hξ' hqP (hact ξ' hξ' hξ'n hξ'o).2 ha'
      exact hinj ⟨hξ'n, hξ'o⟩ ⟨hξn, hξo⟩ (zfNat_injective e)

end Round

end E1154.CTM.Iterand
