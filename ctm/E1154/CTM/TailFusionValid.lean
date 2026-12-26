import E1154.CTM.TailFusion
import E1154.CTM.TailFusionReq
import E1154.CTM.TailFusionRounds

/-!
# Density of the conditions with ground tables (WP3b, §5.3 step 3)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 "Fusion and tables", l. 737-812): below every
condition there is a fusion condition `q` with ground tables `TT`, `BT`, `LT` (`ValidW`). The
fusion runs the rounds of `RoundReq` (`fusion_rounds_canon`); its canonical limit keeps every
coordinate of the sequence from some round on, so

* the trees of the limit agree with those of a late round up to any given height
  (`treeRead_limit`, through `le_ell_of_lt`), and the tree tables of the rounds read the trees of
  the limit;
* the bits tables of the rounds read the bits below the limit (`bitsRead_mono`);
* a coordinate is activated in the round where it is first protected, stays activated in the
  later rounds and in the limit, at one height (`activated_unique`); heights of coordinates first
  protected in different rounds differ by freshness, in one round by the round requirement;

and the tables are chosen in the ground model (`select_fun`). A coordinate `θ` below `β` is first
added to the support (`exists_le_mem_dom`).

* `limit_validW`: the tables of the limit of the rounds;
* `exists_validW`: **density** of the conditions with ground tables containing `θ`.

Search record (26 Dec 2026): uses WP2's `TailRoundExists` (`activated_of_keep`, `bitsRead_mono`,
`heightLe_zfNat`), WP2's `IterandTree` (`le_cap_of_normGe`, `IsCond.normGe_ell`),
topology-by-example's `exists_selector_of_definable`, `collection_of_definable`,
`csIter_succ_insert`, `csIterConcat_props`, `csIter_le_restrict_self`, and this package's
`TailFusion`, `TailFusionReq`, `TailFusionRounds`. New: the statements below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller
open TopologyByExample.Forcing.FinTree.TreeIterSchedule

attribute [local instance] iterFinTree

/-- A norm at least `n` from height `ell n T` on is at most `cap (ell n T)`, so a large `n` puts
`ell n T` above `k`. -/
theorem le_ell_of_lt {T : Set (List ℕ)} (hT : pNorm.IsCond T) {k n : ℕ}
    (hn : (Finset.range (k + 1)).sup pNorm.cap < n) : k ≤ pNorm.ell n T := by
  by_contra h
  have hlt : pNorm.ell n T < k := not_le.mp h
  have h1 := CappedNorm.le_cap_of_normGe hT.tree (hT.normGe_ell n)
  have h2 : pNorm.cap (pNorm.ell n T) ≤ (Finset.range (k + 1)).sup pNorm.cap :=
    Finset.le_sup (f := pNorm.cap) (Finset.mem_range.mpr (by omega))
  omega

/-- A definable total relation on a set of `M` has a choice function in `M`. -/
theorem select_fun (M : CTM.{u}) {I : ZFSet.{u}} (hI : I ∈ M.carrier)
    {R : ZFSet.{u} → ZFSet.{u} → Prop} (hR : Definable2 M.carrier R)
    (hex : ∀ i ∈ I, ∃ b ∈ M.carrier, R i b) :
    ∃ F ∈ M.carrier, IsFunction F ∧ dom F = I ∧ ∀ i ∈ I, R i (apply F i) := by
  obtain ⟨B, hB, hcol⟩ := TransitiveModel.collection_of_definable hR hI hex
  obtain ⟨F, hF, hFf, hFR⟩ := exists_selector_of_definable hI hB hR hcol
  exact ⟨F, hF, isFunction_of_isFunc hFf, dom_eq_of_isFunc hFf, hFR⟩

section Limit

variable (M : CTM.{u}) {β : ZFSet.{u}}
  (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- **Readings pass to a lower bound that keeps the coordinate at a large level.** -/
theorem treeRead_limit {ξ F q s : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier)
    (hle : (csIterPoset M (iterSpec M) hβ).Le q s) (k c n : ℕ) (hkc : k ≤ c)
    (hn : (Finset.range (k + 1)).sup pNorm.cap < n)
    (hkeep : TreeIterKeep M hξ (zfNat.{u} n) q s) (hr : TreeRead M hξ (zfNat.{u} c) F s) :
    ∃ tab, ReadsBy M (PreP M hξ) (restrict q ξ) F tab
      (fun G x ↦ ∀ y, HeightLe (zfNat.{u} k) y → (y ∈ val G (apply q ξ) ↔ y ∈ x)) := by
  obtain ⟨-, tab, htab, hall⟩ := hr
  have hr' := csIter_le_restrict (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ) hβ hle
  refine ⟨tab, htab, fun G hG hg ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hall G hG (hG.upward hg hr'.mem_right hr')
  refine ⟨h1, fun f hf hb y hy ↦ Iff.trans ?_ (h2 f hf hb y (heightLe_mono hkc hy))⟩
  have hk' : IterLeAt (M.extend _ hG).carrier (zfNat.{u} n) (val G (apply q ξ))
      (val G (apply s ξ)) := hkeep G hG hg
  obtain ⟨-, hT, hLe⟩ := hk'
  have em : de ℕ (zfNat.{u} n) = n := nt_zfNat n
  rw [em] at hLe
  obtain ⟨t, -, rfl⟩ := mem_st.mp hy.1
  have ht := ((heightLe_zfNat k t).mp hy).2
  exact hLe.2.1 t (ht.trans (le_ell_of_lt (rd_of_mem_iterP hT).2.1 hn))

/-- **A coordinate below `β` can be added to the support.** -/
theorem exists_le_mem_dom {p θ : ZFSet.{u}} (hp : p ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hθβ : θ ∈ β) : ∃ q, (csIterPoset M (iterSpec M) hβ).Le q p ∧ θ ∈ dom q := by
  by_cases hd : θ ∈ dom p
  · exact ⟨p, ForcingPoset.Le.refl hp, hd⟩
  have hθ : θ ∈ aleph2In M.carrier := csIter_subset_kappa (iterSpec M) hβ hθβ
  have hθ' : θ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
    ZFSet.mem_insert_of_mem _ hθ
  have hrP : restrict p θ ∈ (PreP M hθ).P :=
    (csIter_le_restrict (iterSpec M) hθ' hβ (ForcingPoset.Le.refl hp)).mem_left
  have hσQ : ForcesMem (PreP M hθ) (restrict p θ) (csIterStageQ M (iterSpec M) hθ).qOne
      (csIterStageQ M (iterSpec M) hθ).qP := by
    refine (forcesMem_iff_forall_generic M (PreP M hθ) hrP
      (csIterStageQ M (iterSpec M) hθ).Q_one_mem (csIterStageQ M (iterSpec M) hθ).Q_P_mem
      (csIterStageQ M (iterSpec M) hθ).Q_one_name
      (csIterStageQ M (iterSpec M) hθ).Q_P_name).mpr fun G hG _ ↦ ?_
    rw [← (csIterStageQ M (iterSpec M) hθ).eval_one hG,
      ← (csIterStageQ M (iterSpec M) hθ).eval_P hG]
    exact ((csIterStageQ M (iterSpec M) hθ).eval hG).one_mem_P
  have hδ : insert θ θ ∈ insert (aleph2In M.carrier) (aleph2In M.carrier) :=
    FinTree.TreeIterLocal.succ_mem M hθ
  have hθsub : θ ⊆ insert θ θ := fun _ h ↦ ZFSet.mem_insert_of_mem _ h
  have hδβ : insert θ θ ⊆ β := by
    intro η hη
    rcases ZFSet.mem_insert_iff.mp hη with rfl | h
    · exact hθβ
    exact (csIter_isOrdinal (iterSpec M) hβ).isTransitive _ hθβ h
  obtain ⟨hq₁, hq₁r, -⟩ := csIter_succ_insert (iterSpec M) hθ hδ
    (mem_twoStepP.mpr ⟨hrP, (csIterStageQ M (iterSpec M) hθ).Q_one_mem_B, hσQ⟩)
  have hres : restrict p (insert θ θ) = restrict p θ := by
    ext z
    simp only [mem_restrict]
    constructor
    · rintro ⟨hzp, γ, hγ, η, rfl⟩
      refine ⟨hzp, γ, ?_, η, rfl⟩
      rcases ZFSet.mem_insert_iff.mp hγ with rfl | h
      · exact absurd (mem_dom.mpr ⟨η, hzp⟩) hd
      · exact h
    · rintro ⟨hzp, γ, hγ, η, rfl⟩
      exact ⟨hzp, γ, ZFSet.mem_insert_of_mem _ hγ, η, rfl⟩
  have hq₁le : (csIterPoset M (iterSpec M) hδ).Le
      (insert (ZFSet.pair θ (csIterStageQ M (iterSpec M) hθ).qOne) (restrict p θ))
      (restrict p (insert θ θ)) := by
    rw [hres]
    have h := csIter_le_restrict_self (iterSpec M) hθ' hδ hθsub hq₁
    rwa [hq₁r] at h
  obtain ⟨-, hqres, hqp, -⟩ := csIterConcat_props (iterSpec M) hδ hβ hδβ hq₁ hp hq₁le
  have key : ∀ q, restrict q (insert θ θ) =
      insert (ZFSet.pair θ (csIterStageQ M (iterSpec M) hθ).qOne) (restrict p θ) →
      θ ∈ dom q := by
    intro q hq
    have h2 : θ ∈ dom (restrict q (insert θ θ)) := by
      rw [hq]; exact mem_dom.mpr ⟨_, ZFSet.mem_insert _ _⟩
    rw [dom_restrict] at h2
    exact (ZFSet.mem_inter.mp h2).1
  exact ⟨_, hqp, key _ hqres⟩

/-- **The tables of the limit of the rounds.** -/
theorem limit_validW {τ θ q : ZFSet.{u}} (hτM : τ ∈ M.carrier)
    (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ) (S g : ℕ → ZFSet.{u})
    (hstep : ∀ i : ℕ, StepR M hβ (RoundReq M hβ τ) (zfNat i) (S i) (g i) (S (i+1)) (g (i+1)))
    (hrows : ∀ i : ℕ, ∀ f ∈ ran (g (i+1)), ∀ x y, ZFSet.pair x y ∈ f → x ∈ dom (S i))
    (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hdom : ∀ ξ ∈ dom q, ∃ i : ℕ, ξ ∈ dom (S i))
    (hle : ∀ i : ℕ, (csIterPoset M (iterSpec M) hβ).Le q (S i))
    (hkeep : ∀ ξ (hξ : ξ ∈ aleph2In M.carrier) (i : ℕ), ξ ∈ dom (S i) →
      ∃ N : ℕ, ∀ n ≥ N, TreeIterKeep M hξ (zfNat n) q (S n))
    (hθ : θ ∈ dom q) :
    ∃ TT BT LT, ValidW M hβ τ θ q TT BT LT := by
  classical
  have ht := M.model.trans
  have hn := TransitiveModel.nonempty (M := M.carrier)
  have hω : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hqM : q ∈ M.carrier := ht (csIterPoset M (iterSpec M) hβ).P_mem hq
  have hdqM : dom q ∈ M.carrier := dom_mem hqM
  have hθM : θ ∈ M.carrier := ht hdqM hθ
  have hSP : ∀ i, S i ∈ (csIterPoset M (iterSpec M) hβ).P := fun i ↦ (hle i).mem_right
  have hdc : ∀ a b : ℕ, a ≤ b → dom (S a) ⊆ dom (S b) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ h ↦ h
    | succ k _ ih =>
      exact fun x hx ↦ ((csIterPoset_le_iff (iterSpec M) hβ).mp (hstep k).1).2.2.1 (ih hx)
  have hrc : ∀ a b : ℕ, a ≤ b → ran (g a) ⊆ ran (g b) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ h ↦ h
    | succ k _ ih => exact fun x hx ↦ (hstep k).2.2.1.1 (ih hx)
  have hqd : ∀ i, dom (S i) ⊆ dom q := fun i ↦
    ((csIterPoset_le_iff (iterSpec M) hβ).mp (hle i)).2.2.1
  have hml : ∀ {a b c a' b' c' : ℕ} {ξ : ZFSet.{u}}, a ≤ a' → b ≤ b' → c ≤ c' →
      Marked (g a) (zfNat b) (S c) ξ → Marked (g a') (zfNat b') (S c') ξ := by
    intro a b c a' b' c' ξ ha hb hc hm
    obtain ⟨hd, f, hf, k, hk, hfk⟩ := hm
    exact ⟨hdc c c' hc hd, f, hrc a a' ha hf, k, zfNat_subset_of_le hb hk, hfk⟩
  /- Every coordinate of the limit is marked from some round on. -/
  have hev : ∀ ξ ∈ dom q, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Marked (g (m+1)) (zfNat (m+1)) (S m) ξ := by
    intro ξ hξq
    obtain ⟨i, hi⟩ := hdom ξ hξq
    obtain ⟨f, hf, hall⟩ := (hstep i).2.2.1.2
    obtain ⟨k, hk, hfk⟩ := hall ξ hi
    obtain ⟨j, rfl⟩ := mem_omega_iff.mp hk
    have h0 : Marked (g (i+1)) (zfNat (j+1)) (S i) ξ :=
      ⟨hi, f, hf, zfNat j, zfNat_mem_iff.mpr (Nat.lt_succ_self j), hfk⟩
    exact ⟨i + j, fun m hm ↦ hml (by omega) (by omega) (by omega) h0⟩
  /- The activation of a coordinate, in the round where it is first marked. -/
  have hdata : ∀ ξ ∈ dom q, ∀ hξ : ξ ∈ aleph2In M.carrier, ∃ m : ℕ, ∃ L ∈ M.carrier,
      Marked (g (m+1)) (zfNat (m+1)) (S m) ξ ∧ ¬ Marked (g m) (zfNat m) (S m) ξ ∧
      Activated M hξ L q ∧ (∀ n : ℕ, m + 1 ≤ n → Activated M hξ L (S n)) ∧
      (∀ ξ' ∈ M.carrier, Marked (g m) (zfNat m) (S m) ξ' → ∀ L' ∈ M.carrier,
        (S m ∈ (csIterPoset M (iterSpec M) hβ).P ∧
          ∃ hξ' : ξ' ∈ aleph2In M.carrier, Activated M hξ' L' (S m)) → L' ∈ L) ∧
      (∀ ξ' ∈ M.carrier, Marked (g (m+1)) (zfNat (m+1)) (S m) ξ' →
        ¬ Marked (g m) (zfNat m) (S m) ξ' →
        (S (m+1) ∈ (csIterPoset M (iterSpec M) hβ).P ∧
          ∃ hξ' : ξ' ∈ aleph2In M.carrier, Activated M hξ' L (S (m+1))) → ξ' = ξ) := by
    intro ξ hξq hξ
    have hξM : ξ ∈ M.carrier := ht hdqM hξq
    have hex : ∃ m, Marked (g (m+1)) (zfNat (m+1)) (S m) ξ := by
      obtain ⟨m₀, hm₀⟩ := hev ξ hξq
      exact ⟨m₀, hm₀ m₀ le_rfl⟩
    obtain ⟨m, hm, hmin⟩ : ∃ m, Marked (g (m+1)) (zfNat (m+1)) (S m) ξ ∧
        ∀ m' < m, ¬ Marked (g (m'+1)) (zfNat (m'+1)) (S m') ξ :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m' h ↦ Nat.find_min hex h⟩
    have hnot : ¬ Marked (g m) (zfNat m) (S m) ξ := by
      rintro ⟨-, f, hf, k, hk, hfk⟩
      cases m with
      | zero => exact ZFSet.notMem_empty _ hk
      | succ m' =>
        exact hmin m' (Nat.lt_succ_self m') ⟨hrows m' f hf ξ k hfk, f, hf, k, hk, hfk⟩
    obtain ⟨s', -, hs', -, -, -, hE⟩ := (hstep m).2.1
    subst hs'
    obtain ⟨L, hLM, ⟨-, hξ₁, hact₁⟩, hfresh, hinj⟩ := hE ξ hξM hm hnot
    have hpers : ∀ n : ℕ, m + 1 ≤ n → Activated M hξ L (S n) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hact₁
      | succ k hk ih =>
        obtain ⟨s'', -, -, -, -, hD, -⟩ := (hstep k).2.1
        obtain ⟨-, hξ₂, ha⟩ :=
          hD ξ hξM (hml (by omega) (by omega) (by omega) hm) L hLM ⟨hSP k, hξ, ih⟩
        exact ha
    obtain ⟨i, hi⟩ := hdom ξ hξq
    obtain ⟨N, hN⟩ := hkeep ξ hξ i hi
    refine ⟨m, L, hLM, hm, hnot, ?_, hpers, hfresh, hinj⟩
    exact activated_of_keep hβ hξ (hle (N + m + 4)) (by omega) (hN (N + m + 4) (by omega))
      (hpers (N + m + 4) (by omega))
  /- Injectivity of the activation heights. -/
  have hinjL : ∀ ξ ∈ dom q, ∀ ξ' ∈ dom q, ∀ L,
      (∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ L q) →
      (∃ hξ' : ξ' ∈ aleph2In M.carrier, Activated M hξ' L q) → ξ = ξ' := by
    have hne : ∀ ξ ∈ dom q, ∀ (hξ : ξ ∈ aleph2In M.carrier) (m m' : ℕ) (L L' : ZFSet.{u}),
        L = L' → m < m' → Marked (g (m+1)) (zfNat (m+1)) (S m) ξ →
        (∀ n : ℕ, m + 1 ≤ n → Activated M hξ L (S n)) →
        (∀ ξ'' ∈ M.carrier, Marked (g m') (zfNat m') (S m') ξ'' → ∀ L'' ∈ M.carrier,
          (S m' ∈ (csIterPoset M (iterSpec M) hβ).P ∧
            ∃ hξ'' : ξ'' ∈ aleph2In M.carrier, Activated M hξ'' L'' (S m')) → L'' ∈ L') →
        L ∈ M.carrier → False := by
      intro ξ hξq hξ m m' L L' hLL hlt hmk hp hf hLM
      rw [← hLL] at hf
      exact ZFSet.mem_irrefl L (hf ξ (ht hdqM hξq) (hml (by omega) (by omega) (by omega) hmk) L
        hLM ⟨hSP m', hξ, hp m' (by omega)⟩)
    intro ξ hξq ξ' hξq' L ⟨hξ, ha⟩ ⟨hξ', ha'⟩
    obtain ⟨m, L₁, hL₁M, hmk, -, hq1, hp1, hf1, hi1⟩ := hdata ξ hξq hξ
    obtain ⟨m', L₂, hL₂M, hmk', hnk', hq2, hp2, hf2, -⟩ := hdata ξ' hξq' hξ'
    have e1 : L₁ = L := activated_unique M hβ hξ hq hq1 ha
    have e2 : L₂ = L := activated_unique M hβ hξ' hq hq2 ha'
    rcases lt_trichotomy m m' with hlt | heq | hgt
    · exact (hne ξ hξq hξ m m' L₁ L₂ (e1.trans e2.symm) hlt hmk hp1 hf2 hL₁M).elim
    · have hmk'' : Marked (g (m+1)) (zfNat (m+1)) (S m) ξ' := by rw [heq]; exact hmk'
      have hnk'' : ¬ Marked (g m) (zfNat m) (S m) ξ' := by rw [heq]; exact hnk'
      have ha2 : Activated M hξ' L₁ (S (m+1)) := by
        rw [e1, ← e2]; exact hp2 (m+1) (by omega)
      exact (hi1 ξ' (ht hdqM hξq') hmk'' hnk'' ⟨hSP (m+1), hξ', ha2⟩).symm
    · exact (hne ξ' hξq' hξ' m' m L₂ L₁ (e2.trans e1.symm) hgt hmk' hp2 hf1 hL₂M).elim
  /- The tree tables. -/
  have hTT : ∀ ξ ∈ dom q, ∀ k : ℕ, ∃ F ∈ M.carrier, ∃ tab ∈ M.carrier,
      TreeTab M q ξ (zfNat k) F tab := by
    intro ξ hξq k
    have hξ := coord_lt M hβ hq hξq
    obtain ⟨m₀, hm₀⟩ := hev ξ hξq
    obtain ⟨i, hi⟩ := hdom ξ hξq
    obtain ⟨N, hN⟩ := hkeep ξ hξ i hi
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ : ∃ m : ℕ, m₀ ≤ m ∧ N ≤ m + 1 ∧ k ≤ m + 1 ∧
        (Finset.range (k + 1)).sup pNorm.cap < m + 1 :=
      ⟨m₀ + N + k + (Finset.range (k + 1)).sup pNorm.cap, by omega, by omega, by omega,
        by omega⟩
    obtain ⟨s', -, hs', -, hC, -, -⟩ := (hstep m).2.1
    subst hs'
    obtain ⟨F, hFM, hFd, hFfin, -, -, hξ', hTR⟩ := hC ξ (ht hdqM hξq) (hm₀ m hm1)
    obtain ⟨tab, htab⟩ := treeRead_limit M hβ hξ' (hle (m+1)) k (m+1) (m+1) hm3 hm4
      (hN (m+1) hm2) hTR
    exact ⟨F, hFM, tab, htab.1.1, fun x hx ↦ hqd m (hFd x hx), hFfin.finite, hξ', hTR.1, htab⟩
  /- The bits tables. -/
  have hBT : ∀ i : ℕ, ∃ F ∈ M.carrier, ∃ tab ∈ M.carrier, BitsTab M hβ τ q (zfNat i) F tab := by
    intro i
    obtain ⟨s', -, hs', ⟨F, hFM, hFd, hFfin, -, -, hbr⟩, -⟩ := (hstep i).2.1
    subst hs'
    obtain ⟨tab, htab⟩ := bitsRead_mono (hle (i+1)) hbr
    exact ⟨F, hFM, tab, htab.1.1, fun x hx ↦ hqd i (hFd x hx), hFfin.finite, htab⟩
  /- The choice of the tables in `M`. -/
  obtain ⟨D, hDM, hDmem⟩ : ∃ D ∈ M.carrier, ∀ ξ, ξ ∈ D ↔ ξ ∈ dom q ∧ θ ⊆ ξ :=
    ⟨ZFSet.sep (fun ξ ↦ θ ⊆ ξ) (dom q), TransitiveModel.sep_mem_of_definable
      (P := fun ξ ↦ θ ⊆ ξ) ((Delta0Pred.subset ht hn 0 1).spec hθM).toDefinable hdqM,
      fun ξ ↦ ZFSet.mem_sep⟩
  have dTree := definable_treeTab M hβ
  have dBits := definable_bitsTab M hβ
  have dAct := definable_activated M hβ
  have hRT : Definable2 M.carrier (fun z b ↦ ∃ ξ ∈ M.carrier, ∃ h ∈ M.carrier,
      z = ZFSet.pair ξ h ∧ ∃ F ∈ M.carrier, ∃ tab ∈ M.carrier, b = ZFSet.pair F tab ∧
        (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧ ξ ∈ dom q ∧ TreeTab M q ξ h F tab)) :=
    (DefinablePred.ex (DefinablePred.ex ((Delta0Pred.isPair ht hn 1 0 2).toDefinable.and
      (DefinablePred.ex (DefinablePred.ex ((Delta0Pred.isPair ht hn 1 0 5).toDefinable.and
        ((dTree.reindex fun | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 0 | _ => 1).spec hqM))))))).of_iff
      fun _ _ ↦ Iff.rfl
  have hRB : Definable2 M.carrier (fun j b ↦ ∃ F ∈ M.carrier, ∃ tab ∈ M.carrier,
      b = ZFSet.pair F tab ∧ (q ∈ (csIterPoset M (iterSpec M) hβ).P ∧
        IsName (csIterPoset M (iterSpec M) hβ).P τ ∧ BitsTab M hβ τ q j F tab)) :=
    (DefinablePred.ex (DefinablePred.ex ((Delta0Pred.isPair ht hn 1 0 3).toDefinable.and
      (((dBits.reindex fun | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 1 | _ => 2).spec hτM).spec
        hqM)))).of_iff fun _ _ ↦ Iff.rfl
  have hRL : Definable2 M.carrier (fun ξ L ↦ q ∈ (csIterPoset M (iterSpec M) hβ).P ∧
      ∃ hξ : ξ ∈ aleph2In M.carrier, Activated M hξ L q) :=
    ((dAct.reindex fun | 0 => 1 | 1 => 2 | _ => 0).spec hqM).of_iff fun _ _ ↦ Iff.rfl
  obtain ⟨TT, hTTM, hTTf, hTTd, hTTR⟩ := select_fun M (TransitiveModel.prod_mem hDM hω) hRT
    (by
      intro z hz
      obtain ⟨ξ, hξD, h, hh, rfl⟩ := ZFSet.mem_prod.mp hz
      have hξq := ((hDmem ξ).mp hξD).1
      obtain ⟨k, rfl⟩ := mem_omega_iff.mp hh
      obtain ⟨F, hFM, tab, htabM, htt⟩ := hTT ξ hξq k
      exact ⟨ZFSet.pair F tab, TransitiveModel.pair_mem hFM htabM, ξ, ht hdqM hξq, zfNat k,
        ht hω hh, rfl, F, hFM, tab, htabM, rfl, hq, hξq, htt⟩)
  obtain ⟨BT, hBTM, hBTf, hBTd, hBTR⟩ := select_fun M hω hRB
    (by
      intro j hj
      obtain ⟨i, rfl⟩ := mem_omega_iff.mp hj
      obtain ⟨F, hFM, tab, htabM, hbt⟩ := hBT i
      exact ⟨ZFSet.pair F tab, TransitiveModel.pair_mem hFM htabM, F, hFM, tab, htabM, rfl, hq,
        hτ, hbt⟩)
  obtain ⟨LT, hLTM, hLTf, hLTd, hLTR⟩ := select_fun M hDM hRL
    (by
      intro ξ hξD
      have hξq := ((hDmem ξ).mp hξD).1
      have hξ := coord_lt M hβ hq hξq
      obtain ⟨-, L, hLM, -, -, hLq, -⟩ := hdata ξ hξq hξ
      exact ⟨L, hLM, hq, hξ, hLq⟩)
  refine ⟨TT, BT, LT, hq, hθ, hTTM, hBTM, hLTM, hTTf, hBTf, hLTf, ?_, ?_, ?_, ?_⟩
  · rintro ξ ⟨hξq, hθξ⟩ h hh
    have hz : ZFSet.pair ξ h ∈ ZFSet.prod D ZFSet.omega :=
      ZFSet.pair_mem_prod.mpr ⟨(hDmem ξ).mpr ⟨hξq, hθξ⟩, hh⟩
    refine ⟨by rw [hTTd]; exact hz, ?_⟩
    obtain ⟨ξ', -, h', -, he, F, -, tab, -, hb, -, -, htt⟩ := hTTR _ hz
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨F, tab, hb, htt⟩
  · intro j hj
    refine ⟨by rw [hBTd]; exact hj, ?_⟩
    obtain ⟨F, -, tab, -, hb, -, -, hbt⟩ := hBTR j hj
    exact ⟨F, tab, hb, hbt⟩
  · rintro ξ ⟨hξq, hθξ⟩
    have hz : ξ ∈ D := (hDmem ξ).mpr ⟨hξq, hθξ⟩
    obtain ⟨-, hξ, ha⟩ := hLTR ξ hz
    exact ⟨by rw [hLTd]; exact hz, ha.1, hξ, ha⟩
  · rintro ξ ξ' ⟨hξq, hθξ⟩ ⟨hξq', hθξ'⟩ he
    obtain ⟨-, hξ, ha⟩ := hLTR ξ ((hDmem ξ).mpr ⟨hξq, hθξ⟩)
    obtain ⟨-, hξ', ha'⟩ := hLTR ξ' ((hDmem ξ').mpr ⟨hξq', hθξ'⟩)
    rw [he] at ha
    exact hinjL ξ hξq ξ' hξq' _ ⟨hξ, ha⟩ ⟨hξ', ha'⟩

/-- **Density of the conditions with ground tables** (§5.3 step 3): below every condition of
`P_β` there is a fusion condition with `θ` in its support and ground tables for `τ` from `θ` on.
The coordinate `θ` is asked to lie below `β` (otherwise no condition of `P_β` has it in its
support). -/
theorem exists_validW {θ τ : ZFSet.{u}} (hθ : θ ∈ aleph2In M.carrier) (hθβ : θ ∈ β)
    (hτM : τ ∈ M.carrier) (hτ : IsName (csIterPoset M (iterSpec M) hβ).P τ)
    (hbits : ∀ G, IsGeneric (csIterPoset M (iterSpec M) hβ) G → ∀ k ∈ ZFSet.omega.{u},
      ∃ b ∈ zfNat.{u} 2, ZFSet.pair k b ∈ val G τ) :
    ∀ p ∈ (csIterPoset M (iterSpec M) hβ).P, ∃ q, (csIterPoset M (iterSpec M) hβ).Le q p ∧
      ∃ TT BT LT, ValidW M hβ τ θ q TT BT LT := by
  intro p hp
  obtain ⟨p', hp'p, hθp'⟩ := exists_le_mem_dom M hβ hp hθβ
  obtain ⟨s, -, hsF, hs0, g, hg0, hstep, q, hqP, hqdom, hqle, hqkeep⟩ :=
    fusion_rounds_canon M hβ hp'p.mem_left (R := RoundReq M hβ τ) (definable_roundReq M hβ hτM)
      (fun n u h h' hu hh hh' hrec ↦ exists_roundReq M hβ hτM hτ hbits n hu.mem_left hh hh' hrec)
  have hrows := rows_dom_of_rounds M hβ g hg0 hstep
  have hdom : ∀ ξ ∈ dom q, ∃ i : ℕ, ξ ∈ dom (apply s (zfNat i)) := by
    intro ξ hξ
    rw [hqdom] at hξ
    obtain ⟨b, hb⟩ := mem_dom.mp hξ
    obtain ⟨r, hr, hbr⟩ := ZFSet.mem_sUnion.mp hb
    obtain ⟨i, rfl⟩ := (FinTree.TreeIterFusion.mem_sequence_range hsF).mp hr
    exact ⟨i, mem_dom.mpr ⟨b, hbr⟩⟩
  have hq0 : (csIterPoset M (iterSpec M) hβ).Le q p' := hs0 ▸ hqle _ ZFSet.omega_zero
  have hθq : θ ∈ dom q := ((csIterPoset_le_iff (iterSpec M) hβ).mp hq0).2.2.1 hθp'
  exact ⟨q, hq0.trans hp'p, limit_validW M hβ hτM hτ (fun i ↦ apply s (zfNat i)) g
    (fun i ↦ (hstep i).1) hrows hqP hdom (fun i ↦ hqle _ (zfNat_mem_omega i)) hqkeep hθq⟩

end Limit

end E1154.CTM.Iterand
