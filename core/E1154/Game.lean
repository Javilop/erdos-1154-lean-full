import Mathlib
import E1154.Tables
import E1154.Norm

/-!
# The finite game of §4.2 for one group and one parameter

For an offers function `A`, a group index `j`, scales `Q`, a terminal test `term`
(“some hit in group `j`”), the game is played on a finite set `U` of moves in the
move order. `avoidWin V x` says that Avoid wins from the position where the moves
of `V` (a final segment of `U`) remain to be played, the earlier choices being read
from `x`. At a move of level `k`:
* `k < j` : Hit selects freely;
* `k = j` : Avoid chooses a subfamily of norm `≥ w/Q_j`, Hit selects in it;
* `k > j` : Avoid imposes a requirement of size `≤ ⌊w/Q_k²⌋`, Hit selects an option
  containing it.
Hit wins (`¬ avoidWin`) iff the terminal test passes, by backward induction.
-/

open Set Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

/-! ## Minimal move of a finite set -/

/-- The least move of a nonempty finite set. -/
def minMove (V : Finset (Move I)) (h : V.Nonempty) : Move I :=
  (mlt_wf (I := I)).min (↑V : Set (Move I)) (Finset.coe_nonempty.mpr h)

theorem minMove_mem (V : Finset (Move I)) (h : V.Nonempty) : minMove V h ∈ V :=
  (mlt_wf (I := I)).min_mem (↑V : Set (Move I)) (Finset.coe_nonempty.mpr h)

theorem not_lt_minMove (V : Finset (Move I)) (h : V.Nonempty) {ν : Move I} (hν : ν ∈ V) :
    ¬ mlt ν (minMove V h) :=
  (mlt_wf (I := I)).not_lt_min (↑V : Set (Move I)) (x := ν) hν

theorem mlt_irrefl (μ : Move I) : ¬ mlt μ μ := by
  intro h
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem mlt_trans {μ ν ρ : Move I} (h1 : mlt μ ν) (h2 : mlt ν ρ) : mlt μ ρ := by
  unfold mlt at *
  rcases h1 with ⟨_, _, h1⟩ | ⟨_, h1⟩ <;> rcases h2 with ⟨_, _, h2⟩ | ⟨_, h2⟩
  · exact Prod.Lex.left _ _ (h1.trans h2)
  · exact Prod.Lex.left _ _ h1
  · exact Prod.Lex.left _ _ h2
  · exact Prod.Lex.right _ (h1.trans h2)

theorem mlt_total (μ ν : Move I) : mlt μ ν ∨ μ = ν ∨ mlt ν μ := by
  obtain ⟨a, b⟩ := μ
  obtain ⟨c, d⟩ := ν
  rcases lt_trichotomy a c with h | rfl | h
  · exact Or.inl (Prod.Lex.left _ _ h)
  · rcases lt_trichotomy b d with h' | rfl | h'
    · exact Or.inl (Prod.Lex.right _ h')
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Prod.Lex.right _ h'))
  · exact Or.inr (Or.inr (Prod.Lex.left _ _ h))

/-- Moves of `U` from `μ` on. -/
def fromM (U : Finset (Move I)) (μ : Move I) : Finset (Move I) :=
  U.filter fun ν => ¬ mlt ν μ

/-- Moves of `U` strictly after `μ`. -/
def afterM (U : Finset (Move I)) (μ : Move I) : Finset (Move I) :=
  U.filter fun ν => mlt μ ν

theorem minMove_fromM (U : Finset (Move I)) {μ : Move I} (hμ : μ ∈ U)
    (h : (fromM U μ).Nonempty) : minMove (fromM U μ) h = μ := by
  have hm := minMove_mem _ h
  have hμ' : μ ∈ fromM U μ := mem_filter.mpr ⟨hμ, mlt_irrefl μ⟩
  have h1 := not_lt_minMove _ h hμ'
  have h2 := (mem_filter.mp hm).2
  rcases mlt_total (minMove (fromM U μ) h) μ with h3 | h3 | h3
  · exact absurd h3 h2
  · exact h3
  · exact absurd h3 h1

theorem erase_fromM (U : Finset (Move I)) (μ : Move I) :
    (fromM U μ).erase μ = afterM U μ := by
  ext ν
  simp only [fromM, afterM, mem_erase, mem_filter]
  constructor
  · rintro ⟨hne, hU, hn⟩
    refine ⟨hU, ?_⟩
    rcases mlt_total μ ν with h | h | h
    · exact h
    · exact absurd h.symm hne
    · exact absurd h hn
  · rintro ⟨hU, h⟩
    exact ⟨fun he => mlt_irrefl μ (he ▸ h), hU, fun h' => mlt_irrefl μ (mlt_trans h h')⟩

/-! ## The game -/

/-- One step for Avoid: `φ S` means that Avoid wins after the selection `S`. -/
def stepAvoid (j : ℕ) (Q : ℕ → ℕ) (k : ℕ) (F : Finset Opt) (φ : Opt → Prop) : Prop :=
  if k < j then ∀ S ∈ F, φ S
  else if k = j then ∃ G ⊆ F, wd j F ≤ Q j * wd j G ∧ ∀ S ∈ G, φ S
  else ∃ D ⊆ words k, D.card * (Q k * Q k) ≤ wd k F ∧ ∀ S ∈ F, D ⊆ S → φ S

variable (A : Move I → Path I → Finset Opt) (j : ℕ) (Q : ℕ → ℕ) (term : Path I → Prop)

/-- Avoid wins from the position where the moves of `V` remain. -/
def avoidWin (V : Finset (Move I)) (x : Path I) : Prop :=
  if h : V.Nonempty then
    stepAvoid j Q (minMove V h).2 (A (minMove V h) x)
      (fun S => avoidWin (V.erase (minMove V h)) (Function.update x (minMove V h) S))
  else ¬ term x
termination_by V.card
decreasing_by exact Finset.card_erase_lt_of_mem (minMove_mem V h)

theorem avoidWin_empty (x : Path I) : avoidWin A j Q term ∅ x ↔ ¬ term x := by
  rw [avoidWin]; simp

theorem avoidWin_of_nonempty (V : Finset (Move I)) (h : V.Nonempty) (x : Path I) :
    avoidWin A j Q term V x ↔ stepAvoid j Q (minMove V h).2 (A (minMove V h) x)
      (fun S => avoidWin A j Q term (V.erase (minMove V h)) (Function.update x (minMove V h) S)) := by
  rw [avoidWin, dif_pos h]

/-- Unfolding at a move of `U`. -/
theorem avoidWin_fromM (U : Finset (Move I)) {μ : Move I} (hμ : μ ∈ U) (x : Path I) :
    avoidWin A j Q term (fromM U μ) x ↔ stepAvoid j Q μ.2 (A μ x)
      (fun S => avoidWin A j Q term (afterM U μ) (Function.update x μ S)) := by
  have hne : (fromM U μ).Nonempty := ⟨μ, mem_filter.mpr ⟨hμ, mlt_irrefl μ⟩⟩
  rw [avoidWin_of_nonempty A j Q term _ hne, minMove_fromM U hμ hne, erase_fromM]

theorem fromM_minMove (U : Finset (Move I)) (h : U.Nonempty) :
    fromM U (minMove U h) = U := by
  ext ν; simp only [fromM, mem_filter, and_iff_left_iff_imp]
  exact fun hν => not_lt_minMove U h hν

/-! ## Dependence on earlier choices -/

/-- Tables at moves of `U` depend only on earlier moves of `U`. -/
def Closed (U : Finset (Move I)) : Prop :=
  ∀ ν ∈ U, ∀ x x' : Path I, (∀ ρ ∈ U, mlt ρ ν → x ρ = x' ρ) → A ν x = A ν x'

/-- The terminal test is read on `U`. -/
def ReadOn (U : Finset (Move I)) : Prop :=
  ∀ x x' : Path I, (∀ ρ ∈ U, x ρ = x' ρ) → (term x ↔ term x')

theorem stepAvoid_congr {k : ℕ} {F : Finset Opt} {φ ψ : Opt → Prop} (h : ∀ S, φ S ↔ ψ S) :
    stepAvoid j Q k F φ ↔ stepAvoid j Q k F ψ := by
  have : φ = ψ := funext fun S => propext (h S)
  rw [this]

theorem avoidWin_congr (U : Finset (Move I)) (hA : Closed A U) (ht : ReadOn term U) :
    ∀ (V : Finset (Move I)), V ⊆ U → ∀ x x' : Path I, (∀ ρ ∈ U, ρ ∉ V → x ρ = x' ρ) →
      (avoidWin A j Q term V x ↔ avoidWin A j Q term V x') := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
    intro hV x x' hx
    by_cases hne : V.Nonempty
    · rw [avoidWin_of_nonempty A j Q term V hne, avoidWin_of_nonempty A j Q term V hne]
      set μ := minMove V hne
      have hμ : μ ∈ V := minMove_mem V hne
      have hF : A μ x = A μ x' := by
        apply hA μ (hV hμ) x x'
        intro ρ hρ hρμ
        exact hx ρ hρ (fun hv => not_lt_minMove V hne hv hρμ)
      rw [hF]
      apply stepAvoid_congr
      intro S
      apply ih (V.erase μ) (Finset.erase_ssubset hμ) ((erase_subset _ _).trans hV)
      intro ρ hρ hρV
      by_cases hρμ : ρ = μ
      · subst hρμ; simp
      · rw [Function.update_of_ne hρμ, Function.update_of_ne hρμ]
        exact hx ρ hρ (fun hv => hρV (mem_erase.mpr ⟨hρμ, hv⟩))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, avoidWin_empty, avoidWin_empty]
      exact not_congr (ht x x' fun ρ hρ => hx ρ hρ (fun hv => hne ⟨ρ, hv⟩))

/-- Changing the tables outside `U` does not change the game. -/
theorem avoidWin_tables (A' : Move I → Path I → Finset Opt) (U : Finset (Move I))
    (hAA : ∀ ν ∈ U, A ν = A' ν) :
    ∀ V, V ⊆ U → ∀ x, (avoidWin A j Q term V x ↔ avoidWin A' j Q term V x) := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
    intro hV x
    by_cases hne : V.Nonempty
    · rw [avoidWin_of_nonempty A j Q term V hne, avoidWin_of_nonempty A' j Q term V hne,
        hAA _ (hV (minMove_mem V hne))]
      apply stepAvoid_congr
      intro S
      exact ih _ (Finset.erase_ssubset (minMove_mem V hne)) ((erase_subset _ _).trans hV) _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, avoidWin_empty, avoidWin_empty]

/-! ## Following a winning line -/

/-- If along `x` every move of `U` keeps the label `P`, then the label at the start
propagates to the end. -/
theorem follow (U : Finset (Move I)) (P : Finset (Move I) → Prop)
    (step : ∀ μ ∈ U, P (fromM U μ) → P (afterM U μ)) :
    P U → P ∅ := by
  -- final segments of `U`
  have key : ∀ V : Finset (Move I), V ⊆ U → (∀ μ ∈ V, ∀ ν ∈ U, mlt μ ν → ν ∈ V) →
      P V → P ∅ := by
    intro V
    induction V using Finset.strongInduction with
    | H V ih =>
      intro hV hfin hP
      by_cases hne : V.Nonempty
      · set μ := minMove V hne
        have hμ : μ ∈ V := minMove_mem V hne
        have hVeq : fromM U μ = V := by
          ext ν; simp only [fromM, mem_filter]
          constructor
          · rintro ⟨hνU, hn⟩
            rcases mlt_total μ ν with h | h | h
            · exact hfin μ hμ ν hνU h
            · exact h ▸ hμ
            · exact absurd h hn
          · intro hν; exact ⟨hV hν, not_lt_minMove V hne hν⟩
        have hstep := step μ (hV hμ) (hVeq ▸ hP)
        rw [← erase_fromM, hVeq] at hstep
        apply ih (V.erase μ) (Finset.erase_ssubset hμ) ((erase_subset _ _).trans hV) _ hstep
        intro ρ hρ ν hνU hρν
        have hρV := (mem_erase.mp hρ).2
        refine mem_erase.mpr ⟨?_, hfin ρ hρV ν hνU hρν⟩
        intro hνμ
        rw [hνμ] at hρν
        exact not_lt_minMove V hne hρV hρν
      · rwa [Finset.not_nonempty_iff_eq_empty.mp hne] at hP
  exact key U subset_rfl (fun μ hμ ν hν _ => hν)

/-! ## Bounded families -/

theorem bounded_of_card {A : Finset Opt} (b : ℕ) (h : ∀ S ∈ A, S.card ≤ b) : Bounded A := by
  refine ⟨Finset.range (b + 1), fun S hS hsub => ?_⟩
  have := Finset.card_le_card hsub
  simp at this
  have := h S hS
  omega

/-! ## Rules derived from the labels -/

/-- Hit's choice at a level below `j` (an option whose continuation is Hit-winning). -/
def hitChoiceR (F : Finset Opt) (φ : Opt → Prop) (dflt : Opt) : Opt :=
  if h : ∃ S ∈ F, ¬ φ S then Classical.choose h else dflt

theorem hitChoiceR_spec {F : Finset Opt} {φ : Opt → Prop} (dflt : Opt) (h : ∃ S ∈ F, ¬ φ S) :
    hitChoiceR F φ dflt ∈ F ∧ ¬ φ (hitChoiceR F φ dflt) := by
  unfold hitChoiceR; rw [dif_pos h]; exact Classical.choose_spec h

theorem hitChoiceR_mem {F : Finset Opt} {φ : Opt → Prop} {dflt : Opt} (hd : dflt ∈ F) :
    hitChoiceR F φ dflt ∈ F := by
  by_cases h : ∃ S ∈ F, ¬ φ S
  · exact (hitChoiceR_spec dflt h).1
  · unfold hitChoiceR; rw [dif_neg h]; exact hd

/-- Hit's requirement at level `j`: a witness for the norm of the losing family. -/
def hitReqR (j : ℕ) (F : Finset Opt) (φ : Opt → Prop) : Finset ℕ :=
  if h : ∃ D ⊆ words j, D.card = wd j (F.filter φ) ∧ Miss (F.filter φ) D then
    Classical.choose h else ∅

theorem hitReqR_spec {j : ℕ} {F : Finset Opt} {φ : Opt → Prop} (hb : BoundedIn (words j) F) :
    hitReqR j F φ ⊆ words j ∧ (hitReqR j F φ).card = wd j (F.filter φ) ∧
      Miss (F.filter φ) (hitReqR j F φ) := by
  have h : ∃ D ⊆ words j, D.card = wd j (F.filter φ) ∧ Miss (F.filter φ) D :=
    (hb.mono (filter_subset φ F)).witness
  unfold hitReqR; rw [dif_pos h]; exact Classical.choose_spec h

theorem hitReqR_sub (j : ℕ) (F : Finset Opt) (φ : Opt → Prop) : hitReqR j F φ ⊆ words j := by
  unfold hitReqR
  split
  next h => exact (Classical.choose_spec h).1
  next => exact empty_subset _

/-- Avoid's subfamily at level `j`. -/
def avoidSubR (j : ℕ) (Q : ℕ → ℕ) (F : Finset Opt) (φ : Opt → Prop) : Finset Opt :=
  if h : ∃ G ⊆ F, wd j F ≤ Q j * wd j G ∧ ∀ S ∈ G, φ S then Classical.choose h else F

/-- Avoid's requirement at a level `k > j`. -/
def avoidReqR (Q : ℕ → ℕ) (k : ℕ) (F : Finset Opt) (φ : Opt → Prop) : Finset ℕ :=
  if h : ∃ D ⊆ words k, D.card * (Q k * Q k) ≤ wd k F ∧ ∀ S ∈ F, D ⊆ S → φ S then
    Classical.choose h else ∅

theorem avoidSubR_spec {F : Finset Opt} {φ : Opt → Prop}
    (h : ∃ G ⊆ F, wd j F ≤ Q j * wd j G ∧ ∀ S ∈ G, φ S) :
    avoidSubR j Q F φ ⊆ F ∧ wd j F ≤ Q j * wd j (avoidSubR j Q F φ) ∧
      ∀ S ∈ avoidSubR j Q F φ, φ S := by
  unfold avoidSubR; rw [dif_pos h]; exact Classical.choose_spec h

theorem avoidSubR_keep {F : Finset Opt} {φ : Opt → Prop} (hQ : 1 ≤ Q j) :
    avoidSubR j Q F φ ⊆ F ∧ wd j F ≤ Q j * wd j (avoidSubR j Q F φ) := by
  by_cases h : ∃ G ⊆ F, wd j F ≤ Q j * wd j G ∧ ∀ S ∈ G, φ S
  · exact ⟨(avoidSubR_spec j Q h).1, (avoidSubR_spec j Q h).2.1⟩
  · unfold avoidSubR; rw [dif_neg h]
    exact ⟨subset_rfl, by nlinarith⟩

theorem avoidReqR_spec {k : ℕ} {F : Finset Opt} {φ : Opt → Prop}
    (h : ∃ D ⊆ words k, D.card * (Q k * Q k) ≤ wd k F ∧ ∀ S ∈ F, D ⊆ S → φ S) :
    avoidReqR Q k F φ ⊆ words k ∧ (avoidReqR Q k F φ).card * (Q k * Q k) ≤ wd k F ∧
      ∀ S ∈ F, avoidReqR Q k F φ ⊆ S → φ S := by
  unfold avoidReqR; rw [dif_pos h]; exact Classical.choose_spec h

theorem avoidReqR_cost {k : ℕ} {F : Finset Opt} {φ : Opt → Prop} :
    avoidReqR Q k F φ ⊆ words k ∧ (avoidReqR Q k F φ).card * (Q k * Q k) ≤ wd k F := by
  by_cases h : ∃ D ⊆ words k, D.card * (Q k * Q k) ≤ wd k F ∧ ∀ S ∈ F, D ⊆ S → φ S
  · exact ⟨(avoidReqR_spec Q h).1, (avoidReqR_spec Q h).2.1⟩
  · unfold avoidReqR; rw [dif_neg h]; simp

/-! ## One-step consequences of a Hit-winning position -/

theorem hit_lower_level {k : ℕ} {F : Finset Opt} {φ : Opt → Prop} (hk : k < j)
    (h : ¬ stepAvoid j Q k F φ) : ∃ S ∈ F, ¬ φ S := by
  unfold stepAvoid at h
  rw [if_pos hk] at h
  push Not at h
  exact h

theorem hit_equal_level {F : Finset Opt} {φ : Opt → Prop} (hb : BoundedIn (words j) F)
    (h : ¬ stepAvoid j Q j F φ) :
    hitReqR j F φ ⊆ words j ∧ (hitReqR j F φ).card * Q j < wd j F ∧
      ∀ S ∈ F, hitReqR j F φ ⊆ S → ¬ φ S := by
  unfold stepAvoid at h
  rw [if_neg (lt_irrefl j), if_pos rfl] at h
  push Not at h
  have hs := hitReqR_spec (φ := φ) hb
  have hlt := h (F.filter φ) (filter_subset _ _)
  refine ⟨hs.1, ?_, ?_⟩
  · rw [hs.2.1, mul_comm]
    by_contra hc
    push Not at hc
    obtain ⟨S, hS, hn⟩ := hlt hc
    exact hn (mem_filter.mp hS).2
  · intro S hS hD hφ
    exact hs.2.2 S (mem_filter.mpr ⟨hS, hφ⟩) hD

theorem hit_later_level {k : ℕ} {F : Finset Opt} {φ : Opt → Prop} (hk : j < k)
    (hb : BoundedIn (words k) F) (h : ¬ stepAvoid j Q k F φ) :
    (F.filter fun S => ¬ φ S).Nonempty ∧
      wd k F < Q k * Q k * wd k (F.filter fun S => ¬ φ S) := by
  unfold stepAvoid at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  push Not at h
  constructor
  · obtain ⟨S, hS, _, hn⟩ := h ∅ (empty_subset _) (by simp)
    exact ⟨S, mem_filter.mpr ⟨hS, hn⟩⟩
  · obtain ⟨E, hE, he, hm⟩ := (hb.mono (filter_subset (fun S => ¬ φ S) F)).witness
    change E.card = wd k _ at he
    by_contra hc
    push Not at hc
    obtain ⟨S, hS, hES, hn⟩ := h E hE (by rw [he]; linarith [hc])
    exact hm S (mem_filter.mpr ⟨hS, hn⟩) hES

end

end E1154
