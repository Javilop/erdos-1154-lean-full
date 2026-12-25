import Mathlib
import E1154.Setup

/-!
# Buckets, groups, mesh pairs, markings and exceptions (§2, §4)
-/

open Set Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

namespace Setup

variable {I : Type} [LinearOrder I] (P : Setup I)

/-- Start of bucket `j`: `m = ⌊q^j⌋`. -/
def bs (j : ℕ) : ℕ := bucketStart P.q j

/-- Truncation precision `⌈qm⌉ + 3`. -/
def prec (j : ℕ) : ℕ := ⌈P.q * P.bs j⌉₊ + 3

/-- The test (2) for an input `x̃` in bucket `j`. -/
def testAt (j : ℕ) (y : ℝ × ℝ) (x : ℝ) : Prop :=
  ∃ n, P.bs j ≤ n ∧ n < P.bs (j + 1) ∧ ∃ z ∈ unionAt P.c n,
    |y.1 * x + y.2 - z| ≤ (P.C + 1) / 2 ^ P.bs j

theorem hitTest_iff (y : ℝ × ℝ) (x : Path I) (j : ℕ) :
    HitTest P.R P.q P.C P.c y x j ↔ P.testAt j y (P.R.trunc (P.prec j) x) := Iff.rfl

/-- Group `ℓ`: buckets with `A N_ℓ ≤ m < A N_{ℓ+1}`. -/
def grp (ℓ : ℕ) : Finset ℕ :=
  (range (P.Jb ℓ)).filter fun j => P.Ac * Nk ℓ ≤ P.bs j ∧ P.bs j < P.Ac * Nk (ℓ + 1)

/-- Ordered separated mesh pairs at bucket `j` (numerators over `2^p`). -/
def meshPairs (j : ℕ) : Finset (ℕ × ℕ) :=
  (range (2 ^ P.prec j + 1) ×ˢ range (2 ^ P.prec j + 1)).filter fun a =>
    (2 : ℝ) ^ (-(P.eps * P.bs j)) / 2 ≤ |(a.1 : ℝ) - a.2| / 2 ^ P.prec j

/-- Both inputs of the pair pass the test for `y`. -/
def two (j : ℕ) (a : ℕ × ℕ) (y : ℝ × ℝ) : Prop :=
  P.testAt j y (a.1 / 2 ^ P.prec j) ∧ P.testAt j y (a.2 / 2 ^ P.prec j)

/-- The two-hit set of a pair (inside the parameter box). -/
def TwoHit (j : ℕ) (a : ℕ × ℕ) : Set (ℝ × ℝ) := {y | y ∈ box P.C ∧ P.two j a y}

/-- Level-`m` squares that can meet the box. -/
def sqBox (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(⌈P.C * 2 ^ m⌉ + 1)) (⌈P.C * 2 ^ m⌉ + 1) ×ˢ Finset.Icc (-(⌈P.C * 2 ^ m⌉ + 1)) (⌈P.C * 2 ^ m⌉ + 1)

/-- The marking threshold `2^{(b'-b)m}`. -/
def dm (m : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((P.b' - P.b) * m)⌋₊

/-- Marked squares for a list `I` of pairs. -/
def Mark (j : ℕ) (I : Finset (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  (P.sqBox (P.bs j)).filter fun Qd => 0 < I.card ∧
    I.card ≤ P.dm (P.bs j) * (I.filter fun a => (cell2 (P.bs j) Qd ∩ P.TwoHit j a).Nonempty).card

/-- Sublists of fewer than `K` positions. -/
def subs (s : ℕ) : Finset (Finset ℕ) := (range s).powerset.filter fun T => T.card < P.K

/-- Separated pairs giving double hits for all parameters at the positions `T`. -/
def surv (j : ℕ) (L : List (ℝ × ℝ)) (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P.meshPairs j).filter fun a => ∀ i ∈ T, P.two j a (L.getD i 0)

/-- The exceptions at a visit to group `ℓ` with current list `L`. -/
def Exc (ℓ : ℕ) (L : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ j ∈ P.grp ℓ, ⋃ T ∈ P.subs L.length, ⋃ Qd ∈ P.Mark j (P.surv j L T), cell2 (P.bs j) Qd

/-- Moves read by digit `i`: the essential coordinates of the digit. -/
def digitDeps (i : ℕ) : Finset (Move I) := essOf (P.R.digit i) (Classical.choose (P.R.finite i))

/-- **The moves read by a digit are canonical**: its essential coordinates. -/
theorem mem_digitDeps_iff {i : ℕ} {μ : Move I} : μ ∈ P.digitDeps i ↔ Essential (P.R.digit i) μ :=
  mem_essOf (Classical.choose_spec (P.R.finite i))

theorem digitDeps_spec (i : ℕ) (x y : Path I) (h : ∀ μ ∈ P.digitDeps i, x μ = y μ) :
    P.R.digit i x = P.R.digit i y :=
  essOf_eq (Classical.choose_spec (P.R.finite i)) x y h

/-- Moves read by the tests of group `ℓ`, together with `(i_*, ℓ)`. -/
def Sl (ℓ : ℕ) : Finset (Move I) :=
  insert (P.i₀, ℓ) ((P.grp ℓ).biUnion fun j => (range (P.prec j)).biUnion P.digitDeps)

/-- Terminal win for Hit: some hit in group `ℓ`. -/
def term (ℓ : ℕ) (y : ℝ × ℝ) (x : Path I) : Prop :=
  ∃ j ∈ P.grp ℓ, HitTest P.R P.q P.C P.c y x j

theorem trunc_congr (p : ℕ) (x x' : Path I)
    (h : ∀ i < p, ∀ μ ∈ P.digitDeps i, x μ = x' μ) : P.R.trunc p x = P.R.trunc p x' := by
  unfold Reading.trunc
  apply Finset.sum_congr rfl
  intro i hi
  rw [P.digitDeps_spec i x x' (h i (mem_range.mp hi))]

theorem readOn_term (ℓ : ℕ) (y : ℝ × ℝ) (U : Finset (Move I)) (hU : P.Sl ℓ ⊆ U) :
    ReadOn (P.term ℓ y) U := by
  intro x x' h
  have key : ∀ j ∈ P.grp ℓ, P.R.trunc (P.prec j) x = P.R.trunc (P.prec j) x' := by
    intro j hj
    apply P.trunc_congr
    intro i hi μ hμ
    apply h μ (hU (mem_insert_of_mem (mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr
      ⟨i, mem_range.mpr hi, hμ⟩⟩)))
  unfold term
  constructor
  · rintro ⟨j, hj, hh⟩
    exact ⟨j, hj, by rw [hitTest_iff] at hh ⊢; rwa [← key j hj]⟩
  · rintro ⟨j, hj, hh⟩
    exact ⟨j, hj, by rw [hitTest_iff] at hh ⊢; rwa [key j hj]⟩

theorem anchor_mem_Sl (ℓ : ℕ) : (P.i₀, ℓ) ∈ P.Sl ℓ := mem_insert_self _ _

end Setup

end

end E1154
