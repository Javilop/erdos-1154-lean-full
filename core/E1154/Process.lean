import Mathlib
import E1154.Tests
import E1154.Epoch2
import E1154.Restart

/-!
# Successes, thinnings and restarts (§4.2–§4.3)

The game of group `ℓ` for a parameter `y` is played on the canonical closure of the
test-reading moves. A success thins the tables at levels `> ℓ` at Hit-winning
histories to the Hit-winning selections, appends `y` (with its time stamp) to group
`ℓ`'s list and clears the lists of larger groups. The visits use the schedule
`ℓ₀ + (unpair t).1`, which visits every group infinitely often.
-/

open Set Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

theorem boundedIn_offer {I : Type} [LinearOrder I] (T : Tables I) (μ : Move I) (x : Path I) :
    BoundedIn (words μ.2) (T.offer μ x) :=
  boundedIn_opts (fun S hS => (T.isOpt μ x S hS).2)

theorem wd_pos_offer {I : Type} [LinearOrder I] (T : Tables I) (μ : Move I) (x : Path I) :
    0 < wd μ.2 (T.offer μ x) :=
  wdU_pos_of_nonempty (boundedIn_offer T μ x) (T.nonempty μ x)

namespace Setup

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Setup I)

/-! ## The game of one group -/

/-- The moves of the game: the canonical closure of the test-reading moves. -/
abbrev U (T : Tables I) (ℓ : ℕ) : Finset (Move I) := cl T (P.Sl ℓ)

/-- Avoid wins from the position where the moves of `V` remain. -/
def AW (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (V : Finset (Move I)) (x : Path I) : Prop :=
  avoidWin T.offer ℓ Qk (P.term ℓ y) V x

/-- Avoid wins from the start. -/
def AvoidStart (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) : Prop :=
  P.AW T ℓ y (P.U T ℓ) (fun _ => ∅)

/-- Avoid wins after the selection `S` at `μ`. -/
def phi (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I) (S : Opt) : Prop :=
  P.AW T ℓ y (afterM (P.U T ℓ) μ) (Function.update x μ S)

theorem AW_congr (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (V : Finset (Move I)) (hV : V ⊆ P.U T ℓ)
    (x x' : Path I) (h : ∀ ρ ∈ P.U T ℓ, ρ ∉ V → x ρ = x' ρ) :
    P.AW T ℓ y V x ↔ P.AW T ℓ y V x' :=
  avoidWin_congr T.offer ℓ Qk (P.term ℓ y) (P.U T ℓ) (cl_closed T _)
    (P.readOn_term ℓ y _ (subset_cl T _)) V hV x x' h

theorem AvoidStart_iff (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (x : Path I) :
    P.AvoidStart T ℓ y ↔ P.AW T ℓ y (P.U T ℓ) x :=
  P.AW_congr T ℓ y _ subset_rfl _ _ (fun ρ hρ h => absurd hρ h)

theorem AW_fromM (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) {μ : Move I} (hμ : μ ∈ P.U T ℓ)
    (x : Path I) :
    P.AW T ℓ y (fromM (P.U T ℓ) μ) x ↔ stepAvoid ℓ Qk μ.2 (T.offer μ x) (P.phi T ℓ y μ x) :=
  avoidWin_fromM T.offer ℓ Qk (P.term ℓ y) (P.U T ℓ) hμ x

theorem phi_self (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I) :
    P.phi T ℓ y μ x (x μ) ↔ P.AW T ℓ y (afterM (P.U T ℓ) μ) x := by
  simp [phi, Function.update_eq_self]

theorem AW_empty (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (x : Path I) :
    P.AW T ℓ y ∅ x ↔ ¬ P.term ℓ y x :=
  avoidWin_empty T.offer ℓ Qk (P.term ℓ y) x

theorem mem_fromM_iff {U : Finset (Move I)} {μ ρ : Move I} (hρ : ρ ∈ U) :
    ρ ∉ fromM U μ ↔ mlt ρ μ := by
  simp [fromM, hρ]

theorem AW_fromM_based (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x x' : Path I)
    (h : ∀ ρ ∈ P.U T ℓ, mlt ρ μ → x ρ = x' ρ) :
    P.AW T ℓ y (fromM (P.U T ℓ) μ) x ↔ P.AW T ℓ y (fromM (P.U T ℓ) μ) x' :=
  P.AW_congr T ℓ y _ (filter_subset _ _) x x'
    (fun ρ hρ hn => h ρ hρ ((mem_fromM_iff hρ).mp hn))

theorem phi_based (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x x' : Path I)
    (h : ∀ ρ ∈ P.U T ℓ, mlt ρ μ → x ρ = x' ρ) :
    P.phi T ℓ y μ x = P.phi T ℓ y μ x' := by
  funext S
  apply propext
  apply P.AW_congr T ℓ y _ (filter_subset _ _)
  intro ρ hρ hn
  have hn' : ¬ mlt μ ρ := fun h' => hn (mem_filter.mpr ⟨hρ, h'⟩)
  by_cases he : ρ = μ
  · subst he; simp
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    rcases mlt_total μ ρ with h1 | h1 | h1
    · exact absurd h1 hn'
    · exact absurd h1.symm he
    · exact h ρ hρ h1

/-- The earlier moves on which the game labels at `μ` depend. -/
def before (T : Tables I) (ℓ : ℕ) (μ : Move I) : Finset (Move I) :=
  deps T μ ∪ (P.U T ℓ).filter fun ρ => mlt ρ μ

theorem before_lt (T : Tables I) (ℓ : ℕ) (μ : Move I) : ∀ ρ ∈ P.before T ℓ μ, mlt ρ μ := by
  intro ρ hρ
  rcases mem_union.mp hρ with h | h
  · exact deps_lt T μ ρ h
  · exact (mem_filter.mp h).2

theorem before_spec (T : Tables I) (ℓ : ℕ) (μ : Move I) (x x' : Path I)
    (h : ∀ ρ ∈ P.before T ℓ μ, x ρ = x' ρ) :
    T.offer μ x = T.offer μ x' ∧ P.phi T ℓ y μ x = P.phi T ℓ y μ x' ∧
      (P.AW T ℓ y (fromM (P.U T ℓ) μ) x ↔ P.AW T ℓ y (fromM (P.U T ℓ) μ) x') := by
  have h2 : ∀ ρ ∈ P.U T ℓ, mlt ρ μ → x ρ = x' ρ :=
    fun ρ hρ hlt => h ρ (mem_union_right _ (mem_filter.mpr ⟨hρ, hlt⟩))
  exact ⟨deps_eq T μ x x' (fun ρ hρ => h ρ (mem_union_left _ hρ)),
    P.phi_based T ℓ y μ x x' h2, P.AW_fromM_based T ℓ y μ x x' h2⟩

/-! ## The thinning after a success -/

/-- Thinned offer: at levels `> ℓ`, at Hit-winning histories, keep the Hit-winning
selections. -/
def thinOffer (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I) : Finset Opt :=
  if μ ∈ P.U T ℓ ∧ ℓ < μ.2 ∧ ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x then
    (T.offer μ x).filter fun S => ¬ P.phi T ℓ y μ x S
  else T.offer μ x

theorem thinOffer_sub (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I) :
    P.thinOffer T ℓ y μ x ⊆ T.offer μ x := by
  unfold thinOffer
  split
  · exact filter_subset _ _
  · exact subset_rfl

theorem thinOffer_branch (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I)
    (h : μ ∈ P.U T ℓ ∧ ℓ < μ.2 ∧ ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x) :
    P.thinOffer T ℓ y μ x = (T.offer μ x).filter fun S => ¬ P.phi T ℓ y μ x S := by
  unfold thinOffer; rw [if_pos h]

theorem thinOffer_win (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I)
    (h : μ ∈ P.U T ℓ ∧ ℓ < μ.2 ∧ ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x) :
    (P.thinOffer T ℓ y μ x).Nonempty ∧
      wd μ.2 (T.offer μ x) < Qk μ.2 * Qk μ.2 * wd μ.2 (P.thinOffer T ℓ y μ x) := by
  rw [P.thinOffer_branch T ℓ y μ x h]
  have hs := (P.AW_fromM T ℓ y h.1 x).not.mp h.2.2
  exact hit_later_level ℓ Qk h.2.1 (boundedIn_offer T μ x) hs

theorem thinOffer_based (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) :
    Based mlt μ (P.thinOffer T ℓ y μ) := by
  refine ⟨P.before T ℓ μ, P.before_lt T ℓ μ, fun x x' h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := P.before_spec (y := y) T ℓ μ x x' h
  unfold thinOffer
  rw [h1, h2]
  simp only [h3]

/-- The thinned tables. -/
def thin (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) : Tables I where
  offer := P.thinOffer T ℓ y
  based := P.thinOffer_based T ℓ y
  nonempty μ x := by
    by_cases h : μ ∈ P.U T ℓ ∧ ℓ < μ.2 ∧ ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x
    · exact (P.thinOffer_win T ℓ y μ x h).1
    · unfold thinOffer; rw [if_neg h]; exact T.nonempty μ x
  isOpt μ x S hS := T.isOpt μ x S (P.thinOffer_sub T ℓ y μ x hS)

theorem thin_sub (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I) :
    (P.thin T ℓ y).offer μ x ⊆ T.offer μ x := P.thinOffer_sub T ℓ y μ x

theorem thin_eq (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (hμ : ¬ ℓ < μ.2) :
    (P.thin T ℓ y).offer μ = T.offer μ := by
  funext x
  change P.thinOffer T ℓ y μ x = _
  unfold thinOffer
  rw [if_neg (fun h => hμ h.2.1)]

theorem thin_loss (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (μ : Move I) (x : Path I) :
    wd μ.2 (T.offer μ x) ≤ Qk μ.2 * Qk μ.2 * wd μ.2 ((P.thin T ℓ y).offer μ x) := by
  change _ ≤ _ * wd μ.2 (P.thinOffer T ℓ y μ x)
  by_cases h : μ ∈ P.U T ℓ ∧ ℓ < μ.2 ∧ ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x
  · exact (P.thinOffer_win T ℓ y μ x h).2.le
  · unfold thinOffer; rw [if_neg h]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Qk_pos _) (Qk_pos _))

/-! ## The guarantee for a success -/

/-- Paths following the recorded Hit rules (choices below `ℓ`, requirements at `ℓ`)
through the thinned tables hit `y` in group `ℓ`. -/
theorem guarantee (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ) (hHit : ¬ P.AvoidStart T ℓ y)
    (x : Path I) (hleg : ∀ μ ∈ P.U T ℓ, x μ ∈ (P.thin T ℓ y).offer μ x)
    (hlow : ∀ μ ∈ P.U T ℓ, μ.2 < ℓ → ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x →
      ¬ P.phi T ℓ y μ x (x μ))
    (heq : ∀ μ ∈ P.U T ℓ, μ.2 = ℓ → ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x →
      hitReqR ℓ (T.offer μ x) (P.phi T ℓ y μ x) ⊆ x μ) :
    P.term ℓ y x := by
  have hstart : ¬ P.AW T ℓ y (P.U T ℓ) x := (P.AvoidStart_iff T ℓ y x).not.mp hHit
  have key := follow (P.U T ℓ) (fun V => ¬ P.AW T ℓ y V x) (fun μ hμ hP => by
    show ¬ P.AW T ℓ y (afterM (P.U T ℓ) μ) x
    rw [← P.phi_self]
    have hs := (P.AW_fromM T ℓ y hμ x).not.mp hP
    rcases lt_trichotomy μ.2 ℓ with hk | hk | hk
    · exact hlow μ hμ hk hP
    · have hb : BoundedIn (words ℓ) (T.offer μ x) := hk ▸ boundedIn_offer T μ x
      rw [hk] at hs
      exact (hit_equal_level ℓ Qk hb hs).2.2 (x μ) (P.thin_sub T ℓ y μ x (hleg μ hμ))
        (heq μ hμ hk hP)
    · have hx := hleg μ hμ
      change x μ ∈ P.thinOffer T ℓ y μ x at hx
      rw [P.thinOffer_branch T ℓ y μ x ⟨hμ, hk, hP⟩] at hx
      exact (mem_filter.mp hx).2) hstart
  exact not_not.mp ((P.AW_empty T ℓ y x).not.mp key)

/-! ## The process -/

/-- State: current tables and, for each group, its list of successes `(y, time)`. -/
structure St (I : Type) [LinearOrder I] where
  tab : Tables I
  lst : ℕ → List ((ℝ × ℝ) × ℕ)

/-- The group visited at time `t`. -/
def vis (ℓ0 t : ℕ) : ℕ := ℓ0 + (Nat.unpair t).1

/-- A success is possible at time `t`. -/
def Cond (ℓ0 : ℕ) (s : St I) (t : ℕ) : Prop :=
  ∃ y ∈ P.Y, y ∉ P.Exc (vis ℓ0 t) ((s.lst (vis ℓ0 t)).map Prod.fst) ∧
    ¬ P.AvoidStart s.tab (vis ℓ0 t) y

/-- The successful parameters at time `t`. -/
def candidates (ℓ0 : ℕ) (s : St I) (t : ℕ) : Set (ℝ × ℝ) :=
  {y | y ∈ P.Y ∧ y ∉ P.Exc (vis ℓ0 t) ((s.lst (vis ℓ0 t)).map Prod.fst) ∧
    ¬ P.AvoidStart s.tab (vis ℓ0 t) y}

/-- The chosen successful parameter: the selector applied to the candidates. -/
def pick (ℓ0 : ℕ) (s : St I) (t : ℕ) : ℝ × ℝ := P.sel (P.candidates ℓ0 s t)

theorem pick_spec {ℓ0 : ℕ} {s : St I} {t : ℕ} (h : P.Cond ℓ0 s t) :
    P.pick ℓ0 s t ∈ P.Y ∧ P.pick ℓ0 s t ∉ P.Exc (vis ℓ0 t) ((s.lst (vis ℓ0 t)).map Prod.fst) ∧
      ¬ P.AvoidStart s.tab (vis ℓ0 t) (P.pick ℓ0 s t) := by
  obtain ⟨y, hy, h2, h3⟩ := h
  exact P.sel_mem (P.candidates ℓ0 s t) (fun z hz => hz.1) ⟨y, hy, h2, h3⟩

/-- Append to group `ℓ`, clear larger groups. -/
def newLst (L : ℕ → List ((ℝ × ℝ) × ℕ)) (ℓ : ℕ) (r : (ℝ × ℝ) × ℕ) :
    ℕ → List ((ℝ × ℝ) × ℕ) :=
  fun ℓ' => if ℓ' = ℓ then L ℓ ++ [r] else if ℓ < ℓ' then [] else L ℓ'

/-- One visit. -/
def step (ℓ0 : ℕ) (s : St I) (t : ℕ) : St I :=
  if P.Cond ℓ0 s t then
    ⟨P.thin s.tab (vis ℓ0 t) (P.pick ℓ0 s t), newLst s.lst (vis ℓ0 t) (P.pick ℓ0 s t, t)⟩
  else s

/-- The run of the process. -/
def run (ℓ0 : ℕ) : ℕ → St I
  | 0 => ⟨P.T, fun _ => []⟩
  | t + 1 => P.step ℓ0 (run ℓ0 t) t

variable (ℓ0 : ℕ)

/-- Tables at time `t`. -/
abbrev tab (t : ℕ) : Tables I := (P.run ℓ0 t).tab
/-- Lists at time `t`. -/
abbrev lst (t : ℕ) : ℕ → List ((ℝ × ℝ) × ℕ) := (P.run ℓ0 t).lst
/-- Success at time `t`. -/
abbrev suc (t : ℕ) : Prop := P.Cond ℓ0 (P.run ℓ0 t) t
/-- The parameter chosen at time `t`. -/
abbrev ys (t : ℕ) : ℝ × ℝ := P.pick ℓ0 (P.run ℓ0 t) t

theorem tab_zero : P.tab ℓ0 0 = P.T := rfl

theorem run_succ_pos (t : ℕ) (h : P.suc ℓ0 t) :
    P.run ℓ0 (t + 1) = ⟨P.thin (P.tab ℓ0 t) (vis ℓ0 t) (P.ys ℓ0 t),
      newLst (P.lst ℓ0 t) (vis ℓ0 t) (P.ys ℓ0 t, t)⟩ := by
  show P.step ℓ0 (P.run ℓ0 t) t = _
  unfold step; rw [if_pos h]

theorem run_succ_neg (t : ℕ) (h : ¬ P.suc ℓ0 t) : P.run ℓ0 (t + 1) = P.run ℓ0 t := by
  show P.step ℓ0 (P.run ℓ0 t) t = _
  unfold step; rw [if_neg h]

theorem tab_succ_sub (t : ℕ) (μ : Move I) (x : Path I) :
    (P.tab ℓ0 (t + 1)).offer μ x ⊆ (P.tab ℓ0 t).offer μ x := by
  by_cases h : P.suc ℓ0 t
  · rw [tab, P.run_succ_pos ℓ0 t h]; exact P.thin_sub _ _ _ μ x
  · rw [tab, P.run_succ_neg ℓ0 t h]

theorem tab_anti {u t : ℕ} (hut : u ≤ t) (μ : Move I) (x : Path I) :
    (P.tab ℓ0 t).offer μ x ⊆ (P.tab ℓ0 u).offer μ x := by
  induction t, hut using Nat.le_induction with
  | base => exact subset_rfl
  | succ t _ ih => exact (P.tab_succ_sub ℓ0 t μ x).trans ih

theorem tab_succ_eq (t : ℕ) (μ : Move I) (h : ¬ (P.suc ℓ0 t ∧ vis ℓ0 t < μ.2)) :
    (P.tab ℓ0 (t + 1)).offer μ = (P.tab ℓ0 t).offer μ := by
  by_cases hs : P.suc ℓ0 t
  · rw [tab, P.run_succ_pos ℓ0 t hs]
    exact P.thin_eq _ _ _ μ (fun h' => h ⟨hs, h'⟩)
  · rw [tab, P.run_succ_neg ℓ0 t hs]

theorem tab_const (μ : Move I) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ u, a ≤ u → u < b → ¬ (P.suc ℓ0 u ∧ vis ℓ0 u < μ.2)) :
    (P.tab ℓ0 b).offer μ = (P.tab ℓ0 a).offer μ := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [P.tab_succ_eq ℓ0 b μ (h b hab (Nat.lt_succ_self b))]
    exact ih (fun u hu hub => h u hu (Nat.lt_succ_of_lt hub))

theorem tab_loss (t : ℕ) (μ : Move I) (x : Path I) :
    wd μ.2 ((P.tab ℓ0 t).offer μ x) ≤
      Qk μ.2 * Qk μ.2 * wd μ.2 ((P.tab ℓ0 (t + 1)).offer μ x) := by
  by_cases h : P.suc ℓ0 t
  · rw [show P.tab ℓ0 (t + 1) = _ from congrArg St.tab (P.run_succ_pos ℓ0 t h)]
    exact P.thin_loss _ _ _ μ x
  · rw [show P.tab ℓ0 (t + 1) = P.tab ℓ0 t from congrArg St.tab (P.run_succ_neg ℓ0 t h)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Qk_pos _) (Qk_pos _))

theorem tab_succ_of_suc (t : ℕ) (h : P.suc ℓ0 t) :
    P.tab ℓ0 (t + 1) = P.thin (P.tab ℓ0 t) (vis ℓ0 t) (P.ys ℓ0 t) :=
  congrArg St.tab (P.run_succ_pos ℓ0 t h)

theorem lst_succ (t : ℕ) :
    P.lst ℓ0 (t + 1) = if P.suc ℓ0 t then newLst (P.lst ℓ0 t) (vis ℓ0 t) (P.ys ℓ0 t, t)
      else P.lst ℓ0 t := by
  split
  next h => exact congrArg St.lst (P.run_succ_pos ℓ0 t h)
  next h => exact congrArg St.lst (P.run_succ_neg ℓ0 t h)

theorem lst_zero (ℓ : ℕ) : P.lst ℓ0 0 ℓ = [] := rfl

theorem lst_length_succ (t ℓ : ℕ) :
    (P.lst ℓ0 (t + 1) ℓ).length ≤ (P.lst ℓ0 t ℓ).length + 1 := by
  rw [P.lst_succ]
  split
  · unfold newLst
    split
    next h => subst h; simp
    next => split <;> simp
  · omega

/-! ## The success log -/

/-- The log of successes, by group index `ℓ - ℓ₀`. -/
def flog : Log := fun t => if P.suc ℓ0 t then some (Nat.unpair t).1 else none

theorem before_iff (g t : ℕ) :
    Before (P.flog ℓ0) g t ↔ P.suc ℓ0 t ∧ vis ℓ0 t < ℓ0 + g := by
  unfold Before flog vis
  constructor
  · rintro ⟨i, hi, he⟩
    split at he
    next h => simp at he; subst he; exact ⟨h, by omega⟩
    next => simp at he
  · rintro ⟨h, hv⟩
    exact ⟨(Nat.unpair t).1, by omega, by simp [h]⟩

/-- Loss count at a move: `w_0 ≤ (Q²)^{#lower successes} w_n`. -/
theorem wd_count (μ : Move I) (x : Path I) (n : ℕ) :
    wd μ.2 (P.T.offer μ x) ≤ (Qk μ.2 * Qk μ.2) ^ (lower (P.flog ℓ0) (μ.2 - ℓ0) n).card *
      wd μ.2 ((P.tab ℓ0 n).offer μ x) := by
  induction n with
  | zero => simp [lower]; rfl
  | succ n ih =>
    rw [lower_step]
    split
    next hb =>
      have h := P.tab_loss ℓ0 n μ x
      calc _ ≤ _ := ih
        _ ≤ (Qk μ.2 * Qk μ.2) ^ (lower (P.flog ℓ0) (μ.2 - ℓ0) n).card *
            (Qk μ.2 * Qk μ.2 * wd μ.2 ((P.tab ℓ0 (n + 1)).offer μ x)) :=
          Nat.mul_le_mul_left _ h
        _ = _ := by ring
    next hb =>
      have heq : (P.tab ℓ0 (n + 1)).offer μ = (P.tab ℓ0 n).offer μ := by
        apply P.tab_succ_eq
        rintro ⟨hs, hv⟩
        apply hb
        rw [P.before_iff]
        exact ⟨hs, by unfold vis at hv ⊢; omega⟩
      rw [heq]; exact ih

/-! ## The lists record the successes of the current epoch -/

/-- A record at position `r` of group `ℓ`'s list at time `t`. -/
def RecOK (t ℓ r : ℕ) (rec : (ℝ × ℝ) × ℕ) : Prop :=
  rec.2 < t ∧ P.suc ℓ0 rec.2 ∧ vis ℓ0 rec.2 = ℓ ∧ P.ys ℓ0 rec.2 = rec.1 ∧
    (∀ u, rec.2 ≤ u → u < t → ¬ (P.suc ℓ0 u ∧ vis ℓ0 u < ℓ)) ∧
    P.lst ℓ0 rec.2 ℓ = (P.lst ℓ0 t ℓ).take r

theorem recOK (t ℓ r : ℕ) (hr : r < (P.lst ℓ0 t ℓ).length) :
    P.RecOK ℓ0 t ℓ r ((P.lst ℓ0 t ℓ)[r]) := by
  induction t generalizing r with
  | zero => simp [lst_zero] at hr
  | succ t ih =>
    by_cases hs : P.suc ℓ0 t
    · have hL : P.lst ℓ0 (t + 1) ℓ = newLst (P.lst ℓ0 t) (vis ℓ0 t) (P.ys ℓ0 t, t) ℓ := by
        rw [P.lst_succ, if_pos hs]
      by_cases hv : ℓ = vis ℓ0 t
      · have hL' : P.lst ℓ0 (t + 1) ℓ = P.lst ℓ0 t ℓ ++ [(P.ys ℓ0 t, t)] := by
          rw [hL]; unfold newLst; rw [if_pos hv, hv]
        have hr' := hr
        rw [hL'] at hr'
        simp only [List.length_append, List.length_singleton] at hr'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | heq
        · have hget : (P.lst ℓ0 (t + 1) ℓ)[r] = (P.lst ℓ0 t ℓ)[r] := by
            simp only [hL']; exact List.getElem_append_left hlt
          rw [hget]
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih r hlt
          refine ⟨by omega, h2, h3, h4, fun u hu hut => ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hut with hu' | hu'
            · exact h5 u hu hu'
            · subst hu'; rintro ⟨_, hlt'⟩; omega
          · rw [h6, hL', List.take_append_of_le_length hlt.le]
        · have hget : (P.lst ℓ0 (t + 1) ℓ)[r] = (P.ys ℓ0 t, t) := by
            simp only [hL', heq]; simp
          rw [hget]
          refine ⟨Nat.lt_succ_self t, hs, hv.symm, rfl, fun u hu hut => ?_, ?_⟩
          · have : u = t := by omega
            subst this; rintro ⟨_, hlt'⟩; omega
          · rw [hL', heq]; simp
      · by_cases hlt : vis ℓ0 t < ℓ
        · have : P.lst ℓ0 (t + 1) ℓ = [] := by
            rw [hL]; unfold newLst; rw [if_neg hv, if_pos hlt]
          simp [this] at hr
        · have hL' : P.lst ℓ0 (t + 1) ℓ = P.lst ℓ0 t ℓ := by
            rw [hL]; unfold newLst; rw [if_neg hv, if_neg hlt]
          have hr' : r < (P.lst ℓ0 t ℓ).length := by rw [← hL']; exact hr
          have hget : (P.lst ℓ0 (t + 1) ℓ)[r] = (P.lst ℓ0 t ℓ)[r] := by simp only [hL']
          rw [hget]
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih r hr'
          refine ⟨by omega, h2, h3, h4, fun u hu hut => ?_, by rw [h6, hL']⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hut with hu' | hu'
          · exact h5 u hu hu'
          · subst hu'; rintro ⟨_, hlt'⟩; exact hlt hlt'
    · have hL' : P.lst ℓ0 (t + 1) ℓ = P.lst ℓ0 t ℓ := by rw [P.lst_succ, if_neg hs]
      have hr' : r < (P.lst ℓ0 t ℓ).length := by rw [← hL']; exact hr
      have hget : (P.lst ℓ0 (t + 1) ℓ)[r] = (P.lst ℓ0 t ℓ)[r] := by simp only [hL']
      rw [hget]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih r hr'
      refine ⟨by omega, h2, h3, h4, fun u hu hut => ?_, by rw [h6, hL']⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hut with hu' | hu'
      · exact h5 u hu hu'
      · subst hu'; rintro ⟨h', _⟩; exact hs h'

theorem rec_complete (t ℓ τ : ℕ) (hτ : τ < t) (hs : P.suc ℓ0 τ) (hv : vis ℓ0 τ = ℓ)
    (hno : ∀ u, τ ≤ u → u < t → ¬ (P.suc ℓ0 u ∧ vis ℓ0 u < ℓ)) :
    (P.ys ℓ0 τ, τ) ∈ P.lst ℓ0 t ℓ := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hlt | heq
    · have hin := ih hlt (fun u hu hut => hno u hu (Nat.lt_succ_of_lt hut))
      have ht := hno t hlt.le (Nat.lt_succ_self t)
      rw [P.lst_succ]
      split
      next hst =>
        unfold newLst
        by_cases hvt : ℓ = vis ℓ0 t
        · rw [if_pos hvt, ← hvt]; exact List.mem_append_left _ hin
        · have : ¬ vis ℓ0 t < ℓ := fun h => ht ⟨hst, h⟩
          rw [if_neg hvt, if_neg this]; exact hin
      next => exact hin
    · subst heq
      rw [P.lst_succ, if_pos hs]
      unfold newLst
      rw [if_pos hv.symm, hv]
      simp

/-- Positions of a list are light: each parameter was chosen outside the
exceptions computed from its predecessors. -/
theorem light_list (t ℓ r : ℕ) (hr : r < (P.lst ℓ0 t ℓ).length) :
    ((P.lst ℓ0 t ℓ)[r]).1 ∉ P.Exc ℓ (((P.lst ℓ0 t ℓ).take r).map Prod.fst) ∧
      ((P.lst ℓ0 t ℓ)[r]).1 ∈ P.Y := by
  obtain ⟨_, h2, h3, h4, _, h6⟩ := P.recOK ℓ0 t ℓ r hr
  have hp := P.pick_spec h2
  rw [h3] at hp
  rw [← h4, ← h6]
  exact ⟨hp.2.1, hp.1⟩

end Setup

end

end E1154
