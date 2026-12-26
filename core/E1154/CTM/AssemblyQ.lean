import Mathlib
import E1154.CTM.AssemblyTail

/-!
# Rational witnesses in Theorem 6 and in the forcing input (WP3b)

The dense set in the proof of Proposition `tail` must be definable over the stage model `N_θ`
(`TailDensity.lean`, field `definable`). It is the set of conditions forcing the generic tail
path through a good thinning, so `GoodThin` must be definable over `N_θ`. Two of its numbers are
ambient reals: the box constant `C` and the bucket ratio `q`. Both are rational where they are
used:
* `trapAt_of` calls `TailGeneric` only with the rational constant `C (1 + |z|)`;
* WP5's proof of Theorem 6 (`tableLemmaIn_of`) gives `q = 1 + (d - 2t)/(16 t)` with `d`, `t`
  rational.

This file restates the two interfaces with rational numbers (`GoodThinQ`, `TableLemmaInQ`,
`TailGenericQ`) and proves `trapAt_ofQ`, the copy of `trapAt_of` that uses them. The
conclusion of `TailGenericQ` is the ambient `GoodThin`, as before.

Search record (26 Dec 2026): core `AssemblyStubs` (`GoodThin`, `TableLemmaIn`, `TailGeneric`)
and `AssemblyTail` (`trapAt_of`, `shear_box`, `cutoff_of_noHit`, `avoid_of_not_mem_Zset`) are
used as they are; the statements here are the same with `q : ℚ` and `C : ℚ`.
-/

open Set

namespace E1154.CTM

open Erdos1154 E1154

/-- `GoodThin` with a rational bucket ratio. -/
def GoodThinQ {I : Type} [LinearOrder I] (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode)
    (T : Tables I) (R : Reading I) (T' : Tables I) : Prop :=
  Thinning T T' ∧ (∃ ε, LittleO ε ∧ LossBound T T' ε) ∧
    ∃ y ∈ Y, ∃ q : ℚ, 1 < q ∧ ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest R q C c y x j

theorem GoodThinQ.goodThin {I : Type} [LinearOrder I] {Y : Set (ℝ × ℝ)} {C : ℝ} {c : LineCode}
    {T : Tables I} {R : Reading I} {T' : Tables I} (h : GoodThinQ Y C c T R T') :
    GoodThin Y C c T R T' := by
  obtain ⟨h1, h2, y, hy, q, hq, j₁, hj⟩ := h
  exact ⟨h1, h2, y, hy, q, by exact_mod_cast hq, j₁, hj⟩

/-- **Theorem 6 inside `N`**, with a rational bucket ratio (`TableLemmaIn` with `GoodThinQ`). -/
def TableLemmaInQ (K : Coding) : Prop :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ) (i₀ : I),
    (∀ i, i₀ ≤ i) → K.index ι →
  ∀ (T : Tables I) (A : Activation T) (R : Reading I), K.tables ι T → K.reading ι R →
    Rate T A → AvoidWords T R i₀ →
  ∀ (C t : ℚ), 0 < C → 0 < t → t < 1 →
  ∀ (c : LineCode), K.lineCode c → HasExponent c t →
  ∀ (Y : Set (ℝ × ℝ)), K.pairs Y → Y ⊆ box C → K.DimGt Y (2 * t) →
  ∃ T' : Tables I, K.tables ι T' ∧ GoodThinQ Y C c T R T'

theorem TableLemmaInQ.tableLemmaIn {K : Coding} (h : TableLemmaInQ K) : TableLemmaIn K := by
  intro I _ _ _ ι i₀ hl hι T A R hT hR hrate hav C t hC ht ht1 c hc hct Y hY hYC hdim
  obtain ⟨T', hT', hg⟩ := h I ι i₀ hl hι T A R hT hR hrate hav C t hC ht ht1 c hc hct Y hY hYC hdim
  exact ⟨T', hT', hg.goodThin⟩

/-- **The forcing input of Proposition `tail`** with a rational box constant and a rational
bucket ratio in the hypothesis. The conclusion is the ambient one of `TailGeneric`. -/
def TailGenericQ (K : Coding) (x : ℝ) (Y : Set (ℝ × ℝ)) (C : ℚ) (c : LineCode) : Prop :=
  (∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ) (i₀ : I)
      (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R →
      ∃ T' : Tables I, K.tables ι T' ∧ GoodThinQ Y C c T R T') →
  ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Countable I) (ι : I ↪ ℕ) (i₀ : I)
    (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R ∧
    ∃ T' : Tables I, GoodThin Y C c T R T' ∧ ∃ g : Path I, T'.Legal g ∧ R.val g = x

/-- `TailGeneric` at a rational constant gives `TailGenericQ`. -/
theorem TailGeneric.tailGenericQ {K : Coding} {x : ℝ} {Y : Set (ℝ × ℝ)} {C : ℚ} {c : LineCode}
    (h : TailGeneric K x Y C c) : TailGenericQ K x Y C c := fun hyp =>
  h fun I _ _ _ ι i₀ T A R hs => by
    obtain ⟨T', hT', hg⟩ := hyp I ι i₀ T A R hs
    exact ⟨T', hT', hg.goodThin⟩

/-- **Proposition `tail`** at one stage, from the rational forms of Theorem 6 inside `N_θ` and of
the forcing input (the proof of `trapAt_of`). -/
theorem trapAt_ofQ (K : Coding) (X : Set ℝ) (S : ℕ → Finset ℕ) (hTL : TableLemmaInQ K)
    (hsh : ShearClosed K)
    (hgen : ∀ x ∈ X, 0 ≤ x → x < 1 → x ∉ Zset S → ∀ (Y : Set (ℝ × ℝ)) (C : ℚ) (c : LineCode),
      K.pairs Y → K.lineCode c → 0 < C → Y ⊆ box C → TailGenericQ K x Y C c)
    (hX : ∀ x ∈ X, x - ⌊x⌋ ∈ X) : TrapAt K X S := by
  intro Y hY C hC hYC t ht ht1 hdim B hB hBt x hxX hx
  by_contra hnot
  set z : ℤ := ⌊x⌋ with hzdef
  set x' : ℝ := x - z with hx'def
  have hx'0 : 0 ≤ x' := Int.fract_nonneg x
  have hx'1 : x' < 1 := Int.fract_lt_one x
  have hx'Z : x' ∉ Zset S := by
    intro h
    exact hnot (mem_iUnion.mpr ⟨z, x', h, by simp [hx'def]⟩)
  set C' : ℚ := C * (1 + |(z : ℚ)|) with hC'def
  have hC' : 0 < C' := by
    have : (0 : ℚ) < 1 + |(z : ℚ)| := by positivity
    positivity
  obtain ⟨hY', hdimY'⟩ := hsh z Y hY
  have hdim' := hdimY' (2 * t) hdim
  have hbox := shear_box (z := z) hC hYC
  have hall : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ)
      (i₀ : I) (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R →
      ∃ T' : Tables I, K.tables ι T' ∧ GoodThinQ (shear z Y) (C' : ℝ) B T R T' := by
    intro I _ _ _ ι i₀ T A R hsys
    obtain ⟨hleast, hι, hT, hR, hrate, havoid⟩ := hsys
    exact hTL I ι i₀ hleast hι T A R hT hR hrate havoid C' t hC' ht ht1 B hB hBt
      (shear z Y) hY' hbox hdim'
  obtain ⟨I, _, _, _, ι, i₀, T, A, R, -, T', hgood, g, hg, hgx⟩ :=
    hgen x' (hX x hxX) hx'0 hx'1 hx'Z (shear z Y) C' B hY' hB hC' hbox hall
  obtain ⟨-, -, y, hyY, q, hq, j₁, hno⟩ := hgood
  have hyC := hbox hyY
  obtain ⟨p, hpY, rfl⟩ := hyY
  have hCpos : (0 : ℝ) < (C' : ℝ) := by exact_mod_cast hC'
  have hcut := cutoff_of_noHit R hq hCpos B _ hyC g j₁ (hno g hg)
  obtain ⟨n, hn, j, hj, hcell⟩ := hx p hpY (bucketStart q j₁)
  apply hcut n hn
  refine mem_iUnion₂.mpr ⟨j, hj, ?_⟩
  have heq : p.1 * R.val g + (p.2 + (z : ℝ) * p.1) = p.1 * x + p.2 := by
    rw [hgx, hx'def]; ring
  simpa only [heq] using hcell

end E1154.CTM
