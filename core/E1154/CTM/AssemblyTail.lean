import Mathlib
import E1154.Marking
import E1154.CTM.AssemblyStubs

/-!
# Proposition `tail` (S16) from its three inputs

Paper (`erdos-1154-hausdorff-dimension` v2.1, §6, Proposition `tail`): for a stage `θ`, a
bounded `Y ∈ V[G_θ]` of dimension `> 2t` there, and a line code `B ∈ V[G_θ]` of exponent `t`,
every real of the final model that sends all of `Y` into the limsup set of `B` lies in
`⋃_{z ∈ ℤ} (z + Z(S^θ))`.

Here this is `trapAt_of`, proved from:
* `TableLemmaIn K` (Theorem 6 inside `N_θ`; WP5);
* `TailGeneric` (fusion, freezing, Lemma `thin`, maximum principle, genericity; WP2);
* `ShearClosed K` (the integer shift `(u,v) ↦ (u, v + z u)` keeps `Y` in `N_θ` and keeps its
  internal dimension; WP1, dimension under bi-Lipschitz maps in the model).

Everything else in the paper's proof is done here:
- the integer part of the input and the transformed box `C(1+|z|)`;
- the passage from "no hit from bucket `j₁` on" to "not in the limsup set";
- undoing the shift.

`avoid_of_not_mem_Zset` is the ambient half of the word exclusion (6): on a path whose
first-coordinate selections are the slalom and whose value lies outside `Z(S)`, from some
level on the prefix word is not selected. WP2 combines it with Lemma C
(`AssemblyRows.avoidWords_iff_rows`) to get (6) on all legal paths of the frozen tables.

## Search record

Core `E1154`: `cutoff_of_noHit`, `trunc_le_val`, `Setup.trunc_eq_word`, `Zset`,
`wordCell`, `commonInputs`, `box` are reused. Mathlib: `Int.fract`, `Int.floor`. No
counterpart in topology-by-example (no statement about this forcing). GitHub code search for
`"commonInputs" "Zset"` finds only this repository.
-/

open Set

namespace E1154.CTM

open Erdos1154 E1154

noncomputable section

/-- **Proposition `tail` at one stage.** `K` codes `N_θ`, `X` is the set of reals of the
final model, and `S` is the generic slalom `S^θ`. -/
def TrapAt (K : Coding) (X : Set ℝ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ Y : Set (ℝ × ℝ), K.pairs Y → ∀ C : ℚ, 0 < C → Y ⊆ box C →
  ∀ t : ℚ, 0 < t → t < 1 → K.DimGt Y (2 * t) →
  ∀ B : LineCode, K.lineCode B → HasExponent B t →
  ∀ x ∈ X, x ∈ commonInputs Y (limsupSet cell1 B) →
    x ∈ ⋃ z : ℤ, (fun r => (z : ℝ) + r) '' Zset S

/-- The integer shift of the parameters: `(u, v) ↦ (u, v + z u)`. -/
def shear (z : ℤ) (Y : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, p.2 + (z : ℝ) * p.1)) '' Y

/-- The model is closed under the integer shift, and it keeps the internal dimension
(WP1: the shift is bi-Lipschitz, and plane codes of the model transform into plane codes of
the model). -/
def ShearClosed (K : Coding) : Prop :=
  ∀ (z : ℤ) (Y : Set (ℝ × ℝ)), K.pairs Y → K.pairs (shear z Y) ∧
    ∀ s : ℚ, K.DimGt Y s → K.DimGt (shear z Y) s

theorem shear_box {z : ℤ} {Y : Set (ℝ × ℝ)} {C : ℚ} (hC : 0 < C) (hY : Y ⊆ box C) :
    shear z Y ⊆ box ((C * (1 + |(z : ℚ)|) : ℚ) : ℝ) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hY hp
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC.le
  have hu : |p.1| ≤ C := abs_le.mpr ⟨h1, h2⟩
  have hv : |p.2| ≤ C := abs_le.mpr ⟨h3, h4⟩
  have hz : |(z : ℝ) * p.1| ≤ |(z : ℝ)| * C := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have hsum : |p.2 + (z : ℝ) * p.1| ≤ C * (1 + |(z : ℝ)|) := by
    calc |p.2 + (z : ℝ) * p.1| ≤ |p.2| + |(z : ℝ) * p.1| := abs_add_le _ _
      _ ≤ C + |(z : ℝ)| * C := add_le_add hv hz
      _ = C * (1 + |(z : ℝ)|) := by ring
  have hcast : (((C * (1 + |(z : ℚ)|) : ℚ) : ℝ)) = C * (1 + |(z : ℝ)|) := by
    push_cast; rfl
  have hle : (C : ℝ) ≤ C * (1 + |(z : ℝ)|) := by
    nlinarith [abs_nonneg (z : ℝ)]
  rw [hcast]
  refine ⟨⟨?_, ?_⟩, abs_le.mp hsum⟩
  · linarith
  · linarith

/-- The value of a reading lies in the closed dyadic cell of its own prefix word. -/
theorem val_mem_wordCell {I : Type} [LinearOrder I] (R : Reading I) (k : ℕ) (g : Path I) :
    R.val g ∈ wordCell k (R.word (Nk k) g) := by
  obtain ⟨h1, h2⟩ := trunc_le_val R (Nk k) g
  rw [Setup.trunc_eq_word] at h1 h2
  unfold wordCell cell1
  have hp : (0 : ℝ) < 2 ^ Nk k := by positivity
  have he : (1 / 2 : ℝ) ^ Nk k = 1 / 2 ^ Nk k := by rw [one_div_pow]
  refine ⟨?_, ?_⟩
  · push_cast; exact h1
  · push_cast
    rw [he] at h2
    calc R.val g ≤ (R.word (Nk k) g : ℝ) / 2 ^ Nk k + 1 / 2 ^ Nk k := h2
      _ = ((R.word (Nk k) g : ℝ) + 1) / 2 ^ Nk k := by ring

/-- **Word exclusion, ambient half.** On a path whose selections at the first coordinate are
the slalom `S`, if the value lies outside `Z(S)` then from some level on the prefix word is
not selected. -/
theorem avoid_of_not_mem_Zset {I : Type} [LinearOrder I] (R : Reading I) (i₀ : I) (S : ℕ → Finset ℕ)
    (g : Path I) (hg : ∀ k, g (i₀, k) = S k) (hx : R.val g ∉ Zset S) :
    ∃ k₀, ∀ k ≥ k₀, R.word (Nk k) g ∉ g (i₀, k) := by
  by_contra h
  push Not at h
  apply hx
  intro K
  obtain ⟨k, hk, hw⟩ := h K
  rw [hg k] at hw
  exact ⟨k, hk, _, hw, val_mem_wordCell R k g⟩

/-- **Proposition `tail`** at one stage, from Theorem 6 inside `N_θ` (WP5), the forcing input
(WP2) and shift invariance (WP1). -/
theorem trapAt_of (K : Coding) (X : Set ℝ) (S : ℕ → Finset ℕ) (hTL : TableLemmaIn K)
    (hsh : ShearClosed K)
    (hgen : ∀ x ∈ X, 0 ≤ x → x < 1 → x ∉ Zset S → ∀ (Y : Set (ℝ × ℝ)) (C : ℝ) (c : LineCode),
      K.pairs Y → K.lineCode c → 0 < C → Y ⊆ box C → TailGeneric K x Y C c)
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
  -- every frozen tail system admits a good thinning: Theorem 6 inside `N_θ`
  have hall : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (ι : I ↪ ℕ)
      (i₀ : I) (T : Tables I) (A : Activation T) (R : Reading I), FrozenSystem K ι i₀ T A R →
      ∃ T' : Tables I, K.tables ι T' ∧ GoodThin (shear z Y) (C' : ℝ) B T R T' := by
    intro I _ _ _ ι i₀ T A R hsys
    obtain ⟨hleast, hι, hT, hR, hrate, havoid⟩ := hsys
    exact hTL I ι i₀ hleast hι T A R hT hR hrate havoid C' t hC' ht ht1 B hB hBt
      (shear z Y) hY' hbox hdim'
  obtain ⟨I, _, _, _, ι, i₀, T, A, R, -, T', hgood, g, hg, hgx⟩ :=
    hgen x' (hX x hxX) hx'0 hx'1 hx'Z (shear z Y) C' B hY' hB (by exact_mod_cast hC') hbox hall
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

end

end E1154.CTM
