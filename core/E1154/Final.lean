import Mathlib
import E1154.EpochBound

/-!
# Stabilization and simultaneous avoidance (§4.5)

From the epoch bound: the cumulative counts, stabilization of every level, the
stabilized tables `T*`, the final lists, the stable visits (no success, so Avoid
wins outside the final exceptions), the choice of one parameter outside the limsup
of the exceptions, and the simultaneous enforcement of its Avoid strategies.
-/

open Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

namespace Setup

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Setup I) (ℓ0 : ℕ)

/-- Caps indexed by group number. -/
def Cg (i : ℕ) : ℕ := P.cap (ℓ0 + i)

theorem prod_le_Pfull (g : ℕ) : ∏ i ∈ range g, (1 + P.Cg ℓ0 i) ≤ P.Pfull (ℓ0 + g) := by
  unfold Pfull Cg
  rw [prod_range_add]
  apply Nat.le_mul_of_pos_left
  exact Finset.prod_pos fun _ _ => by omega

theorem Pfull_pos (k : ℕ) : 0 < P.Pfull k := Finset.prod_pos fun _ _ => by omega

theorem lower_mono' (g : ℕ) {m n : ℕ} (h : m ≤ n) :
    (lower (P.flog ℓ0) g m).card ≤ (lower (P.flog ℓ0) g n).card :=
  Finset.card_le_card (lower_mono _ g h)

theorem flog_some {t g : ℕ} (h : P.flog ℓ0 t = some g) : P.suc ℓ0 t ∧ vis ℓ0 t = ℓ0 + g := by
  unfold flog at h
  split at h
  next hs => simp at h; exact ⟨hs, by unfold vis; omega⟩
  next => simp at h

variable (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ)
include hG

theorem listBound (g : ℕ) : ∀ n, (lower (P.flog ℓ0) g n).card + 1 ≤
    ∏ i ∈ range g, (1 + P.Cg ℓ0 i) → (P.lst ℓ0 n (ℓ0 + g)).length ≤ P.cap (ℓ0 + g) := by
  intro n
  induction n with
  | zero => intro _; simp [lst_zero]
  | succ n ih =>
    intro hb
    have hb' := (P.lower_mono' ℓ0 g (Nat.le_succ n)).trans_lt (Nat.lt_of_succ_le hb)
    have h1 := ih (by omega)
    have h2 := P.lst_length_succ ℓ0 n (ℓ0 + g)
    apply P.batch ℓ0 (n + 1) (ℓ0 + g) (by omega) (hG _ (by omega)) (by omega)
    rw [show ℓ0 + g - ℓ0 = g by omega]
    exact hb.trans (P.prod_le_Pfull ℓ0 g)

theorem within : Within (P.flog ℓ0) (P.Cg ℓ0) := by
  intro g n hbud a
  by_cases hne : (epoch (P.flog ℓ0) g n a).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  set E := epoch (P.flog ℓ0) g n a
  set τm := E.max' hne
  have hτm : τm ∈ E := E.max'_mem hne
  obtain ⟨hτmn, hfm, hlm⟩ := mem_epoch.mp hτm
  have hsub : E ⊆ ((P.lst ℓ0 (τm + 1) (ℓ0 + g)).map Prod.snd).toFinset := by
    intro τ hτ
    obtain ⟨_, hf, hl⟩ := mem_epoch.mp hτ
    have hle : τ ≤ τm := E.le_max' τ hτ
    obtain ⟨hs, hv⟩ := P.flog_some ℓ0 hf
    have hin := P.rec_complete ℓ0 (τm + 1) (ℓ0 + g) τ (by omega) hs hv (by
      intro u hu hut ⟨hsu, hvu⟩
      have hbef : Before (P.flog ℓ0) g u := (P.before_iff ℓ0 g u).mpr ⟨hsu, hvu⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hut with hlt | heq
      · have h1 : (lower (P.flog ℓ0) g (u + 1)).card = (lower (P.flog ℓ0) g u).card + 1 := by
          rw [lower_step, dif_pos hbef]
        have h2 := P.lower_mono' ℓ0 g hu
        have h3 := P.lower_mono' ℓ0 g (show u + 1 ≤ τm by omega)
        omega
      · subst heq
        obtain ⟨_, hv'⟩ := P.flog_some ℓ0 hfm
        omega)
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨_, hin, rfl⟩
  have hb : (lower (P.flog ℓ0) g (τm + 1)).card + 1 ≤ ∏ i ∈ range g, (1 + P.Cg ℓ0 i) :=
    le_trans (Nat.succ_le_succ (P.lower_mono' ℓ0 g (by omega))) hbud
  calc E.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ((P.lst ℓ0 (τm + 1) (ℓ0 + g)).map Prod.snd).length := List.toFinset_card_le _
    _ = (P.lst ℓ0 (τm + 1) (ℓ0 + g)).length := List.length_map _
    _ ≤ P.cap (ℓ0 + g) := P.listBound ℓ0 hG g _ hb
    _ = P.Cg ℓ0 g := rfl

theorem cum (g n : ℕ) : (lower (P.flog ℓ0) g n).card + 1 ≤ ∏ i ∈ range g, (1 + P.Cg ℓ0 i) :=
  cumulative (P.within ℓ0 hG) g n

theorem len_le (ℓ n : ℕ) (hℓ : ℓ0 ≤ ℓ) : (P.lst ℓ0 n ℓ).length ≤ P.cap ℓ := by
  have := P.listBound ℓ0 hG (ℓ - ℓ0) n (P.cum ℓ0 hG _ n)
  rwa [show ℓ0 + (ℓ - ℓ0) = ℓ by omega] at this

/-! ## Stabilized tables -/

/-- The least time after which group `g` sees no more successes. -/
def stop (g : ℕ) : ℕ := Nat.find (stabilizes (P.within ℓ0 hG) g)

theorem stop_spec (g : ℕ) : ∀ t ≥ P.stop ℓ0 hG g, ¬ Before (P.flog ℓ0) g t :=
  Nat.find_spec (stabilizes (P.within ℓ0 hG) g)

theorem settle (μ : Move I) (u : ℕ) (hu : P.stop ℓ0 hG (μ.2 - ℓ0) ≤ u) :
    (P.tab ℓ0 u).offer μ = (P.tab ℓ0 (P.stop ℓ0 hG (μ.2 - ℓ0))).offer μ := by
  apply P.tab_const ℓ0 μ hu
  intro u' hu' _ ⟨hs, hv⟩
  apply P.stop_spec ℓ0 hG (μ.2 - ℓ0) u' hu'
  rw [P.before_iff]
  refine ⟨hs, ?_⟩
  unfold vis at hv ⊢
  omega

/-- The stabilized tables. -/
def Tstar : Tables I where
  offer μ := (P.tab ℓ0 (P.stop ℓ0 hG (μ.2 - ℓ0))).offer μ
  based μ := (P.tab ℓ0 _).based μ
  nonempty μ x := (P.tab ℓ0 _).nonempty μ x
  isOpt μ x := (P.tab ℓ0 _).isOpt μ x

theorem Tstar_eq (μ : Move I) (u : ℕ) (hu : P.stop ℓ0 hG (μ.2 - ℓ0) ≤ u) :
    (P.tab ℓ0 u).offer μ = (P.Tstar ℓ0 hG).offer μ := P.settle ℓ0 hG μ u hu

/-- **The stabilized tables are eventual values** of the process tables. -/
theorem Tstar_offer_eq_iff (μ : Move I) (x : Path I) (v : Finset Opt) :
    (P.Tstar ℓ0 hG).offer μ x = v ↔ ∃ u₀, ∀ u ≥ u₀, (P.tab ℓ0 u).offer μ x = v := by
  constructor
  · rintro rfl
    exact ⟨P.stop ℓ0 hG (μ.2 - ℓ0), fun u hu => by rw [P.Tstar_eq ℓ0 hG μ u hu]⟩
  · rintro ⟨u₀, hu₀⟩
    have h := P.Tstar_eq ℓ0 hG μ (max u₀ (P.stop ℓ0 hG (μ.2 - ℓ0))) (le_max_right _ _)
    rw [← h]
    exact hu₀ _ (le_max_left _ _)

theorem Tstar_sub (μ : Move I) (x : Path I) : (P.Tstar ℓ0 hG).offer μ x ⊆ P.T.offer μ x :=
  P.tab_anti ℓ0 (Nat.zero_le _) μ x

/-- The process loss at a move of level `k`. -/
theorem Tstar_loss (μ : Move I) (x : Path I) :
    wd μ.2 (P.T.offer μ x) ≤ 2 ^ (2 * lq μ.2 * (P.Pfull μ.2 - 1)) *
      wd μ.2 ((P.Tstar ℓ0 hG).offer μ x) := by
  have h := P.wd_count ℓ0 μ x (P.stop ℓ0 hG (μ.2 - ℓ0))
  have hc := P.cum ℓ0 hG (μ.2 - ℓ0) (P.stop ℓ0 hG (μ.2 - ℓ0))
  have hP : ∏ i ∈ range (μ.2 - ℓ0), (1 + P.Cg ℓ0 i) ≤ P.Pfull μ.2 := by
    by_cases hk : ℓ0 ≤ μ.2
    · have := P.prod_le_Pfull ℓ0 (μ.2 - ℓ0)
      rwa [show ℓ0 + (μ.2 - ℓ0) = μ.2 by omega] at this
    · rw [show μ.2 - ℓ0 = 0 by omega]; simp; exact P.Pfull_pos _
  set c := (lower (P.flog ℓ0) (μ.2 - ℓ0) (P.stop ℓ0 hG (μ.2 - ℓ0))).card
  have hQ : Qk μ.2 * Qk μ.2 = 2 ^ (2 * lq μ.2) := by unfold Qk; rw [← pow_add]; ring_nf
  calc _ ≤ _ := h
    _ ≤ (Qk μ.2 * Qk μ.2) ^ (P.Pfull μ.2 - 1) * wd μ.2 ((P.Tstar ℓ0 hG).offer μ x) := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (Nat.mul_pos (Qk_pos _) (Qk_pos _)) (by omega)
    _ = _ := by rw [hQ, ← pow_mul]

/-! ## Final lists and stable visits -/

def Lfin (ℓ : ℕ) : List ((ℝ × ℝ) × ℕ) := P.lst ℓ0 (P.stop ℓ0 hG (ℓ - ℓ0 + 1)) ℓ

theorem lst_const (ℓ : ℕ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ u, a ≤ u → u < b → ¬ (P.suc ℓ0 u ∧ vis ℓ0 u ≤ ℓ)) :
    P.lst ℓ0 b ℓ = P.lst ℓ0 a ℓ := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [P.lst_succ]
    split
    next hs =>
      have hv : ℓ < vis ℓ0 b := by
        by_contra hc; exact h b hab (Nat.lt_succ_self b) ⟨hs, by omega⟩
      unfold newLst
      rw [if_neg (by omega), if_neg (by omega)]
      exact ih fun u hu hub => h u hu (Nat.lt_succ_of_lt hub)
    next => exact ih fun u hu hub => h u hu (Nat.lt_succ_of_lt hub)

theorem lst_final (ℓ u : ℕ) (hℓ : ℓ0 ≤ ℓ) (hu : P.stop ℓ0 hG (ℓ - ℓ0 + 1) ≤ u) :
    P.lst ℓ0 u ℓ = P.Lfin ℓ0 hG ℓ := by
  apply P.lst_const ℓ0 hG ℓ hu
  intro u' hu' _ ⟨hs, hv⟩
  apply P.stop_spec ℓ0 hG (ℓ - ℓ0 + 1) u' hu'
  rw [P.before_iff]
  exact ⟨hs, by omega⟩

/-- **The final lists are eventual values** of the process lists. -/
theorem Lfin_eq_iff (ℓ : ℕ) (hℓ : ℓ0 ≤ ℓ) (L : List ((ℝ × ℝ) × ℕ)) :
    P.Lfin ℓ0 hG ℓ = L ↔ ∃ u₀, ∀ u ≥ u₀, P.lst ℓ0 u ℓ = L := by
  constructor
  · rintro rfl
    exact ⟨P.stop ℓ0 hG (ℓ - ℓ0 + 1), fun u hu => P.lst_final ℓ0 hG ℓ u hℓ hu⟩
  · rintro ⟨u₀, hu₀⟩
    have h := P.lst_final ℓ0 hG ℓ (max u₀ (P.stop ℓ0 hG (ℓ - ℓ0 + 1))) hℓ (le_max_right _ _)
    rw [← h]
    exact hu₀ _ (le_max_left _ _)

theorem Lfin_len (ℓ : ℕ) (hℓ : ℓ0 ≤ ℓ) : (P.Lfin ℓ0 hG ℓ).length ≤ P.cap ℓ :=
  P.len_le ℓ0 hG ℓ _ hℓ

/-- At a stable visit Avoid wins for every parameter outside the final exceptions. -/
theorem avoid_final (ℓ : ℕ) (hℓ : ℓ0 ≤ ℓ) (y : ℝ × ℝ) (hy : y ∈ P.Y)
    (hexc : y ∉ P.Exc ℓ ((P.Lfin ℓ0 hG ℓ).map Prod.fst)) :
    P.AvoidStart (P.Tstar ℓ0 hG) ℓ y := by
  set g := ℓ - ℓ0
  set Us := P.U (P.Tstar ℓ0 hG) ℓ
  set M := Us.sup (fun μ => P.stop ℓ0 hG (μ.2 - ℓ0)) + P.stop ℓ0 hG (g + 1)
  set t := Nat.pair g M
  have htM : M ≤ t := Nat.right_le_pair g M
  have hvis : vis ℓ0 t = ℓ := by unfold vis; simp [t, g]; omega
  have hlst : P.lst ℓ0 t ℓ = P.Lfin ℓ0 hG ℓ :=
    P.lst_final ℓ0 hG ℓ t hℓ (by show P.stop ℓ0 hG (g + 1) ≤ t; omega)
  have hns : ¬ P.suc ℓ0 t := by
    intro hs
    apply P.stop_spec ℓ0 hG (g + 1) t (by omega)
    rw [P.before_iff]
    exact ⟨hs, by omega⟩
  have hagree : ∀ μ ∈ Us, (P.tab ℓ0 t).offer μ = (P.Tstar ℓ0 hG).offer μ := by
    intro μ hμ
    apply P.Tstar_eq ℓ0 hG μ t
    have : P.stop ℓ0 hG (μ.2 - ℓ0) ≤ Us.sup (fun μ => P.stop ℓ0 hG (μ.2 - ℓ0)) :=
      Finset.le_sup (f := fun μ => P.stop ℓ0 hG (μ.2 - ℓ0)) hμ
    omega
  have hcl : P.U (P.tab ℓ0 t) ℓ = Us := cl_congr _ (fun μ hμ => (hagree μ hμ).symm)
  -- no success at `t`
  have hA : P.AvoidStart (P.tab ℓ0 t) ℓ y := by
    by_contra hc
    apply hns
    refine ⟨y, hy, ?_, ?_⟩
    · rw [hvis, show (P.run ℓ0 t).lst ℓ = P.Lfin ℓ0 hG ℓ from hlst]; exact hexc
    · rw [hvis]; exact hc
  unfold AvoidStart AW at hA ⊢
  rw [hcl] at hA
  exact (avoidWin_tables (P.tab ℓ0 t).offer ℓ Qk (P.term ℓ y) (P.Tstar ℓ0 hG).offer Us hagree
    Us subset_rfl _).mp hA

/-! ## Simultaneous avoidance -/

variable (Ts : Tables I) (ℓ1 : ℕ) (y : ℝ × ℝ)

omit hG

def fAW (ℓ : ℕ) (μ : Move I) (x : Path I) : Prop :=
  μ ∈ P.U Ts ℓ ∧ P.AW Ts ℓ y (fromM (P.U Ts ℓ) μ) x

def fSub (μ : Move I) (x : Path I) : Finset Opt :=
  if ℓ1 ≤ μ.2 ∧ P.fAW Ts y μ.2 μ x then avoidSubR μ.2 Qk (Ts.offer μ x) (P.phi Ts μ.2 y μ x)
  else Ts.offer μ x

def fReq (ℓ : ℕ) (μ : Move I) (x : Path I) : Finset ℕ :=
  if P.fAW Ts y ℓ μ x then avoidReqR Qk μ.2 (Ts.offer μ x) (P.phi Ts ℓ y μ x) else ∅

def fDun (μ : Move I) (x : Path I) : Finset ℕ :=
  (Finset.Ico ℓ1 μ.2).biUnion fun ℓ => P.fReq Ts y ℓ μ x

def fOffer (μ : Move I) (x : Path I) : Finset Opt :=
  keep (P.fSub Ts ℓ1 y μ x) (P.fDun Ts ℓ1 y μ x)

theorem fAW_congr (ℓ : ℕ) (μ : Move I) (x x' : Path I)
    (h : ∀ ρ ∈ P.before Ts ℓ μ, x ρ = x' ρ) : P.fAW Ts y ℓ μ x ↔ P.fAW Ts y ℓ μ x' := by
  unfold fAW
  rw [(P.before_spec (y := y) Ts ℓ μ x x' h).2.2]

theorem fOffer_based (μ : Move I) : Based mlt μ (P.fOffer Ts ℓ1 y μ) := by
  refine ⟨deps Ts μ ∪ (Finset.Icc ℓ1 μ.2).biUnion (fun ℓ => P.before Ts ℓ μ), ?_, ?_⟩
  · intro ν hν
    rcases mem_union.mp hν with h | h
    · exact deps_lt _ μ ν h
    · obtain ⟨ℓ, _, hℓ⟩ := mem_biUnion.mp h
      exact P.before_lt _ ℓ μ ν hℓ
  · intro x x' h
    have hoff : Ts.offer μ x = Ts.offer μ x' :=
      deps_eq _ μ x x' fun ν hν => h ν (mem_union_left _ hν)
    have hb : ∀ ℓ ∈ Finset.Icc ℓ1 μ.2, ∀ ρ ∈ P.before Ts ℓ μ, x ρ = x' ρ :=
      fun ℓ hℓ ρ hρ => h ρ (Finset.mem_union_right _ (mem_biUnion.mpr ⟨ℓ, hℓ, hρ⟩))
    have hsub : P.fSub Ts ℓ1 y μ x = P.fSub Ts ℓ1 y μ x' := by
      unfold fSub
      by_cases hk : ℓ1 ≤ μ.2
      · have hb' := hb μ.2 (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
        have hc := P.fAW_congr Ts y μ.2 μ x x' hb'
        have hphi := (P.before_spec (y := y) Ts μ.2 μ x x' hb').2.1
        by_cases hcx : ℓ1 ≤ μ.2 ∧ P.fAW Ts y μ.2 μ x
        · rw [if_pos hcx, if_pos ⟨hk, hc.mp hcx.2⟩, hoff, hphi]
        · rw [if_neg hcx, if_neg (fun h' => hcx ⟨hk, hc.mpr h'.2⟩), hoff]
      · rw [if_neg (fun h' => hk h'.1), if_neg (fun h' => hk h'.1), hoff]
    have hdun : P.fDun Ts ℓ1 y μ x = P.fDun Ts ℓ1 y μ x' := by
      unfold fDun
      apply biUnion_congr rfl
      intro ℓ hℓ
      have hℓ' : ℓ ∈ Finset.Icc ℓ1 μ.2 := by
        rw [Finset.mem_Ico] at hℓ; exact Finset.mem_Icc.mpr ⟨hℓ.1, hℓ.2.le⟩
      have hc := P.fAW_congr Ts y ℓ μ x x' (hb ℓ hℓ')
      have hphi := (P.before_spec (y := y) Ts ℓ μ x x' (hb ℓ hℓ')).2.1
      unfold fReq
      by_cases hcx : P.fAW Ts y ℓ μ x
      · rw [if_pos hcx, if_pos (hc.mp hcx), hoff, hphi]
      · rw [if_neg hcx, if_neg (fun h' => hcx (hc.mpr h'))]
    unfold fOffer
    rw [hsub, hdun]

theorem fSub_spec (μ : Move I) (x : Path I) :
    P.fSub Ts ℓ1 y μ x ⊆ Ts.offer μ x ∧
      wd μ.2 (Ts.offer μ x) ≤ Qk μ.2 * wd μ.2 (P.fSub Ts ℓ1 y μ x) := by
  unfold fSub
  split
  · exact avoidSubR_keep μ.2 Qk (one_le_Qk _)
  · exact ⟨subset_rfl, Nat.le_mul_of_pos_left _ (Qk_pos _)⟩

theorem fDun_spec (μ : Move I) (x : Path I) :
    P.fDun Ts ℓ1 y μ x ⊆ words μ.2 ∧
      (P.fDun Ts ℓ1 y μ x).card * (Qk μ.2 * Qk μ.2) ≤ μ.2 * wd μ.2 (Ts.offer μ x) := by
  have hreq : ∀ ℓ, P.fReq Ts y ℓ μ x ⊆ words μ.2 ∧
      (P.fReq Ts y ℓ μ x).card * (Qk μ.2 * Qk μ.2) ≤ wd μ.2 (Ts.offer μ x) := by
    intro ℓ
    unfold fReq
    split
    · exact avoidReqR_cost Qk
    · simp
  refine ⟨biUnion_subset.mpr fun ℓ _ => (hreq ℓ).1, ?_⟩
  calc _ ≤ (∑ ℓ ∈ Finset.Ico ℓ1 μ.2, (P.fReq Ts y ℓ μ x).card) * (Qk μ.2 * Qk μ.2) :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ ℓ ∈ Finset.Ico ℓ1 μ.2, (P.fReq Ts y ℓ μ x).card * (Qk μ.2 * Qk μ.2) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _ℓ ∈ Finset.Ico ℓ1 μ.2, wd μ.2 (Ts.offer μ x) :=
        Finset.sum_le_sum fun ℓ _ => (hreq ℓ).2
    _ = (μ.2 - ℓ1) * wd μ.2 (Ts.offer μ x) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem fOffer_norm (hQ : ∀ k ≥ ℓ1, 2 * k ≤ Qk k) (μ : Move I) (x : Path I) :
    0 < wd μ.2 (P.fOffer Ts ℓ1 y μ x) ∧
      wd μ.2 (Ts.offer μ x) ≤ 2 * Qk μ.2 * wd μ.2 (P.fOffer Ts ℓ1 y μ x) := by
  obtain ⟨hGF, hwG⟩ := P.fSub_spec Ts ℓ1 y μ x
  obtain ⟨hDU, hD⟩ := P.fDun_spec Ts ℓ1 y μ x
  have hw : 0 < wd μ.2 (Ts.offer μ x) := wd_pos_offer Ts μ x
  set k := μ.2
  set F := Ts.offer μ x
  set G := P.fSub Ts ℓ1 y μ x
  set D := P.fDun Ts ℓ1 y μ x
  have hQ0 := Qk_pos k
  have hwG0 : 0 < wd k G := by
    by_contra hc; push Not at hc
    have : wd k G = 0 := by omega
    rw [this] at hwG; omega
  have hbG : BoundedIn (words k) G := (boundedIn_offer Ts μ x).mono hGF
  have hkeep := wdU_keep hbG hDU
  change wd k G ≤ wd k (keep G D) + D.card at hkeep
  -- `2 |D| ≤ wd G`
  have h2D : 2 * D.card ≤ wd k G := by
    by_cases hk : ℓ1 ≤ k
    · have hQk := hQ k hk
      have h1 : D.card * Qk k * Qk k ≤ k * Qk k * wd k G := by
        calc D.card * Qk k * Qk k = D.card * (Qk k * Qk k) := by ring
          _ ≤ k * wd k F := hD
          _ ≤ k * (Qk k * wd k G) := Nat.mul_le_mul_left _ hwG
          _ = k * Qk k * wd k G := by ring
      have h2 : D.card * Qk k ≤ k * wd k G := by
        have : D.card * Qk k * Qk k ≤ k * wd k G * Qk k := by
          calc _ ≤ _ := h1
            _ = k * wd k G * Qk k := by ring
        exact Nat.le_of_mul_le_mul_right this hQ0
      have h3 : 2 * D.card * Qk k ≤ wd k G * Qk k := by
        calc 2 * D.card * Qk k = 2 * (D.card * Qk k) := by ring
          _ ≤ 2 * (k * wd k G) := Nat.mul_le_mul_left _ h2
          _ = (2 * k) * wd k G := by ring
          _ ≤ Qk k * wd k G := Nat.mul_le_mul_right _ hQk
          _ = wd k G * Qk k := by ring
      exact Nat.le_of_mul_le_mul_right h3 hQ0
    · have : D = ∅ := by
        unfold D fDun
        rw [Finset.Ico_eq_empty (by omega)]
        simp
      rw [this]; simp
  constructor
  · show 0 < wd k (keep G D)
    omega
  · show wd k F ≤ 2 * Qk k * wd k (keep G D)
    calc wd k F ≤ Qk k * wd k G := hwG
      _ ≤ Qk k * (2 * wd k (keep G D)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * Qk k * wd k (keep G D) := by ring

/-- The final tables. -/
def finalT (hQ : ∀ k ≥ ℓ1, 2 * k ≤ Qk k) : Tables I where
  offer := P.fOffer Ts ℓ1 y
  based := P.fOffer_based Ts ℓ1 y
  nonempty μ x := nonempty_of_wdU_pos (P.fOffer_norm Ts ℓ1 y hQ μ x).1
  isOpt μ x S hS := Ts.isOpt μ x S ((P.fSub_spec Ts ℓ1 y μ x).1 (mem_keep.mp hS).1)

/-- Every path of the final tables loses every game of a group `ℓ ≥ ℓ₁` won by Avoid. -/
theorem final_avoid (hQ : ∀ k ≥ ℓ1, 2 * k ≤ Qk k) (ℓ : ℕ) (hℓ : ℓ1 ≤ ℓ)
    (hA : P.AvoidStart Ts ℓ y) (x : Path I) (hx : (P.finalT Ts ℓ1 y hQ).Legal x) :
    ¬ P.term ℓ y x := by
  have hstart : P.AW Ts ℓ y (P.U Ts ℓ) x := (P.AvoidStart_iff Ts ℓ y x).mp hA
  have key := follow (P.U Ts ℓ) (fun V => P.AW Ts ℓ y V x) (fun μ hμ hP => by
    show P.AW Ts ℓ y (afterM (P.U Ts ℓ) μ) x
    rw [← P.phi_self]
    have hs := (P.AW_fromM Ts ℓ y hμ x).mp hP
    have hxm : x μ ∈ P.fOffer Ts ℓ1 y μ x := hx μ
    unfold fOffer at hxm
    obtain ⟨hxG, hxD⟩ := mem_keep.mp hxm
    have hxF : x μ ∈ Ts.offer μ x := (P.fSub_spec Ts ℓ1 y μ x).1 hxG
    unfold stepAvoid at hs
    rcases lt_trichotomy μ.2 ℓ with hk | hk | hk
    · rw [if_pos hk] at hs
      exact hs _ hxF
    · rw [if_neg (by omega), if_pos hk] at hs
      have hsub : P.fSub Ts ℓ1 y μ x = avoidSubR μ.2 Qk (Ts.offer μ x) (P.phi Ts μ.2 y μ x) := by
        unfold fSub
        rw [if_pos ⟨by omega, hμ |> fun h => by rw [hk]; exact h, by rw [hk]; exact hP⟩]
      rw [hsub] at hxG
      rw [← hk] at hs
      have := (avoidSubR_spec μ.2 Qk hs).2.2 _ hxG
      rwa [hk] at this
    · rw [if_neg (by omega), if_neg (by omega)] at hs
      have hreq : P.fReq Ts y ℓ μ x = avoidReqR Qk μ.2 (Ts.offer μ x) (P.phi Ts ℓ y μ x) := by
        unfold fReq; rw [if_pos ⟨hμ, hP⟩]
      have hsubD : P.fReq Ts y ℓ μ x ⊆ x μ :=
        (subset_biUnion_of_mem (fun ℓ => P.fReq Ts y ℓ μ x)
          (Finset.mem_Ico.mpr ⟨hℓ, hk⟩)).trans hxD
      rw [hreq] at hsubD
      exact (avoidReqR_spec Qk hs).2.2 _ hxF hsubD) hstart
  exact (P.AW_empty Ts ℓ y x).mp key

end Setup

end

end E1154
