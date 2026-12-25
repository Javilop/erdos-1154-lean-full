import Mathlib
import E1154.Codes
import E1154.Arena
import E1154.Norm

/-!
# Systems of finite tables (§3 of the paper) and the statement of Theorem 6

Moves are pairs `(i,k)` (coordinate, level), ordered coordinate first.
A *table system* assigns to every move a nonempty finite family of options,
depending on finitely many strictly earlier selections (`Based`).
Tables are total; only their values on legal histories matter (the paper:
"we need tables only on legal histories").

`TableLemma` is the statement of Theorem 6 in the strengthened form of the
README ("every legal path through the thinned tables fails the hit test (2) in
every bucket `m ≥ m₀`"), which is the form used in §6.
-/

open Set Filter
open scoped Topology

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

variable {I : Type} [LinearOrder I]

/-- Moves `(i,k)`: coordinate `i`, level `k`. -/
abbrev Move (I : Type) := I × ℕ

/-- The order on moves: lexicographic, coordinate first. -/
def mlt : Move I → Move I → Prop := Prod.Lex (· < ·) (· < ·)

theorem mlt_wf [WellFoundedLT I] : WellFounded (mlt (I := I)) :=
  WellFounded.prod_lex wellFounded_lt wellFounded_lt

/-- An option is a finite set of words; a word of level `k` is a natural `< 2^{N_k}`
(a binary sequence of length `N_k`). -/
abbrev Opt := Finset ℕ

/-- A path assigns an option to every move. -/
abbrev Path (I : Type) := Move I → Opt

/-- Options of level `k`: at most `2^{B_k}` words of length `N_k`. -/
def IsOpt (k : ℕ) (S : Opt) : Prop := (∀ w ∈ S, w < 2 ^ Nk k) ∧ S.card ≤ 2 ^ Bk k

/-- A system of finite tables. -/
structure Tables (I : Type) [LinearOrder I] where
  offer : Move I → Path I → Finset Opt
  based : ∀ μ, Based mlt μ (offer μ)
  nonempty : ∀ μ x, (offer μ x).Nonempty
  isOpt : ∀ μ x, ∀ S ∈ offer μ x, IsOpt μ.2 S

/-- A legal path makes a permitted choice at every move. -/
def Tables.Legal (T : Tables I) (x : Path I) : Prop := Run T.offer x

/-- Activation levels: at most `k+1` coordinates are active at level `k`, and
before activation a move is deterministic. -/
structure Activation (T : Tables I) where
  L : I → ℕ
  few : ∀ k, ∃ F : Finset I, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1
  det : ∀ i k, k < L i → ∀ x, (T.offer (i, k) x).card = 1

/-- A reading of a real in `[0,1]`: binary digits, each given by a finite table. -/
structure Reading (I : Type) where
  digit : ℕ → Path I → Bool
  finite : ∀ j, ∃ S : Finset (Move I), ∀ x y : Path I,
    (∀ μ ∈ S, x μ = y μ) → digit j x = digit j y

/-- The bit as a real number. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

/-- The value `x = ∑ d_j 2^{-(j+1)}`. -/
def Reading.val (R : Reading I) (x : Path I) : ℝ := ∑' j, bit (R.digit j x) * (1 / 2 : ℝ) ^ (j + 1)

/-- The prefix of length `n` as a word (a natural `< 2^n`). -/
def Reading.word (R : Reading I) (n : ℕ) (x : Path I) : ℕ :=
  ∑ j ∈ Finset.range n, if R.digit j x then 2 ^ (n - 1 - j) else 0

/-- The truncation to `p` binary places. -/
def Reading.trunc (R : Reading I) (p : ℕ) (x : Path I) : ℝ :=
  ∑ j ∈ Finset.range p, bit (R.digit j x) * (1 / 2 : ℝ) ^ (j + 1)

/-- Condition (5): eventually, at every active move on every legal history,
`log w ≥ B_k/2`, where `w` is the norm relative to the level-`k` words
(`wd`, see `Norm.lean`; `wd_allOpts` shows the full family has norm `2^{B_k}+1`). -/
def Rate (T : Tables I) (A : Activation T) : Prop :=
  ∃ K, ∀ k ≥ K, ∀ i, A.L i ≤ k → ∀ x, T.Legal x → 2 ^ (Bk k / 2) ≤ wd k (T.offer (i, k) x)

/-- Condition (6): eventually the prefix of the input is excluded from the
selection at the first coordinate. -/
def AvoidWords (T : Tables I) (R : Reading I) (i₀ : I) : Prop :=
  ∃ k₀, ∀ x, T.Legal x → ∀ k ≥ k₀, R.word (Nk k) x ∉ x (i₀, k)

/-- A thinning keeps nonempty subfamilies (nonemptiness is part of `Tables`). -/
def Thinning (T T' : Tables I) : Prop := ∀ μ x, T'.offer μ x ⊆ T.offer μ x

/-- The loss of `T'` against `T` at level `k` is at most `ε k` (in log norm),
on every surviving history. -/
def LossBound (T T' : Tables I) (ε : ℕ → ℕ) : Prop :=
  ∀ μ x, T'.Legal x → wd μ.2 (T.offer μ x) ≤ 2 ^ ε μ.2 * wd μ.2 (T'.offer μ x)

/-- `ε = o(B_k)`. -/
def LittleO (ε : ℕ → ℕ) : Prop := ∀ d : ℕ, 0 < d → ∀ᶠ k in atTop, d * ε k ≤ Bk k

/-- The start of bucket `j`: `⌊q^j⌋`. -/
def bucketStart (q : ℝ) (j : ℕ) : ℕ := ⌊q ^ j⌋₊

/-- The hit test (2) for bucket `j` (indexed by `m = ⌊q^j⌋`), with the truncation
`x_m` to `⌈qm⌉+3` binary places. Distance to the empty set is infinite. -/
def HitTest (R : Reading I) (q C : ℝ) (c : LineCode) (y : ℝ × ℝ) (x : Path I) (j : ℕ) : Prop :=
  ∃ n, bucketStart q j ≤ n ∧ n < bucketStart q (j + 1) ∧ ∃ z ∈ unionAt c n,
    |y.1 * R.trunc (⌈q * bucketStart q j⌉₊ + 3) x + y.2 - z| ≤ (C + 1) / 2 ^ bucketStart q j

/-- The parameter box `[-C,C]²`. -/
def box (C : ℝ) : Set (ℝ × ℝ) := Icc (-C) C ×ˢ Icc (-C) C

/-- **Theorem 6 (table lemma)**, strengthened conclusion. The dimension hypothesis
`dim_H Y > 2t` is stated through codes (equivalent by Lemma 3, see
`dimGt_iff_codes`), so that it can be relativised to an intermediate model. -/
def TableLemma : Prop :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] (i₀ : I), (∀ i, i₀ ≤ i) →
  ∀ (T : Tables I) (A : Activation T) (R : Reading I),
    Rate T A → AvoidWords T R i₀ →
  ∀ (C t : ℝ), 0 < C → 0 < t → t < 1 →
  ∀ (c : LineCode), HasExponent c t →
  ∀ (Y : Set (ℝ × ℝ)), Y ⊆ box C →
    (∃ d > 2 * t, ∀ e : PlaneCode, HasExponent e d → ¬ Y ⊆ limsupSet cell2 e) →
  ∃ y ∈ Y, ∃ T' : Tables I, Thinning T T' ∧ (∃ ε, LittleO ε ∧ LossBound T T' ε) ∧
    ∃ q > (1 : ℝ), ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest R q C c y x j

/-! ## Elementary facts -/

theorem trunc_le_val (R : Reading I) (p : ℕ) (x : Path I) :
    R.trunc p x ≤ R.val x ∧ R.val x ≤ R.trunc p x + (1 / 2 : ℝ) ^ p := by
  have hs : Summable fun j => bit (R.digit j x) * (1 / 2 : ℝ) ^ (j + 1) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (bit_nonneg _) (by positivity))
      (fun j => ?_) ((summable_geometric_two).mul_right (1 / 2))
    calc bit (R.digit j x) * (1 / 2 : ℝ) ^ (j + 1) ≤ 1 * (1 / 2 : ℝ) ^ (j + 1) := by
          gcongr; exact bit_le_one _
      _ = (1 / 2) ^ j * (1 / 2) := by ring
  have h := hs.sum_add_tsum_nat_add p
  have htail : ∑' j, bit (R.digit (j + p) x) * (1 / 2 : ℝ) ^ (j + p + 1) ≤ (1 / 2 : ℝ) ^ p := by
    have hs2 : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j * ((1 / 2) ^ p * (1 / 2)) :=
      (summable_geometric_two).mul_right _
    calc ∑' j, bit (R.digit (j + p) x) * (1 / 2 : ℝ) ^ (j + p + 1)
        ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j * ((1 / 2) ^ p * (1 / 2)) := by
          refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff p).mpr hs) hs2
          calc bit (R.digit (j + p) x) * (1 / 2 : ℝ) ^ (j + p + 1)
              ≤ 1 * (1 / 2 : ℝ) ^ (j + p + 1) := by gcongr; exact bit_le_one _
            _ = (1 / 2 : ℝ) ^ j * ((1 / 2) ^ p * (1 / 2)) := by ring
      _ = (1 / 2 : ℝ) ^ p := by rw [tsum_mul_right, tsum_geometric_two]; ring
  have hnn : 0 ≤ ∑' j, bit (R.digit (j + p) x) * (1 / 2 : ℝ) ^ (j + p + 1) :=
    tsum_nonneg fun j => mul_nonneg (bit_nonneg _) (by positivity)
  unfold Reading.val Reading.trunc
  constructor <;> linarith

/-- Actual membership implies the hit test. -/
theorem hitTest_of_mem (R : Reading I) {q C : ℝ} (hq : 1 < q) (hC : 0 < C) (c : LineCode)
    (y : ℝ × ℝ) (hy : y ∈ box C) (x : Path I) (j n : ℕ) (hn1 : bucketStart q j ≤ n)
    (hn2 : n < bucketStart q (j + 1)) (hmem : y.1 * R.val x + y.2 ∈ unionAt c n) :
    HitTest R q C c y x j := by
  refine ⟨n, hn1, hn2, _, hmem, ?_⟩
  set m := bucketStart q j
  set p := ⌈q * m⌉₊ + 3
  have hmp : m ≤ p := by
    have : (m : ℝ) ≤ q * m := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : q * m ≤ ⌈q * m⌉₊ := Nat.le_ceil _
    have : (m : ℝ) ≤ ⌈q * m⌉₊ := this.trans h2
    have : m ≤ ⌈q * m⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨h1, h2⟩ := trunc_le_val R p x
  have hu : |y.1| ≤ C := abs_le.mpr hy.1
  have hd : |R.trunc p x - R.val x| ≤ (1 / 2 : ℝ) ^ p := by
    rw [abs_le]; constructor <;> linarith
  have hpm : (1 / 2 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmp
  calc |y.1 * R.trunc p x + y.2 - (y.1 * R.val x + y.2)| = |y.1| * |R.trunc p x - R.val x| := by
        rw [← abs_mul]; ring_nf
    _ ≤ C * (1 / 2 : ℝ) ^ m := by
        apply mul_le_mul hu (hd.trans hpm) (abs_nonneg _) hC.le
    _ ≤ (C + 1) * (1 / 2 : ℝ) ^ m := by gcongr; linarith
    _ = (C + 1) / 2 ^ m := by rw [one_div_pow, mul_one_div]

theorem bucketStart_tendsto {q : ℝ} (hq : 1 < q) : Tendsto (bucketStart q) atTop atTop := by
  unfold bucketStart
  exact tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq)

theorem bucketStart_mono {q : ℝ} (hq : 1 < q) : Monotone (bucketStart q) := by
  intro a b hab
  unfold bucketStart
  exact Nat.floor_mono (pow_le_pow_right₀ hq.le hab)

/-- Every index beyond the start of bucket `j₁` lies in a bucket `j ≥ j₁`. -/
theorem exists_bucket {q : ℝ} (hq : 1 < q) (j₁ n : ℕ) (hn : bucketStart q j₁ ≤ n) :
    ∃ j ≥ j₁, bucketStart q j ≤ n ∧ n < bucketStart q (j + 1) := by
  classical
  have hex : ∃ j, n < bucketStart q j :=
    ((bucketStart_tendsto hq).eventually (eventually_gt_atTop n)).exists
  let j' := Nat.find hex
  have hj' : n < bucketStart q j' := Nat.find_spec hex
  have hpos : j₁ < j' := by
    by_contra h; push Not at h
    exact absurd (hj'.trans_le (bucketStart_mono hq h)) (not_lt.mpr hn)
  refine ⟨j' - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
  exact not_lt.mp (Nat.find_min hex (show j' - 1 < j' by omega))

/-- The membership form of Theorem 6: a common cutoff for actual membership. -/
theorem cutoff_of_noHit (R : Reading I) {q C : ℝ} (hq : 1 < q) (hC : 0 < C) (c : LineCode)
    (y : ℝ × ℝ) (hy : y ∈ box C) (x : Path I) (j₁ : ℕ)
    (h : ∀ j ≥ j₁, ¬ HitTest R q C c y x j) :
    ∀ n ≥ bucketStart q j₁, y.1 * R.val x + y.2 ∉ unionAt c n := by
  intro n hn hmem
  obtain ⟨j, hj, h1, h2⟩ := exists_bucket hq j₁ n hn
  exact h j hj (hitTest_of_mem R hq hC c y hy x j n h1 h2 hmem)

/-- Lemma 3 gives the equivalence of `dim_H Y > s` with the code form used in
`TableLemma`. -/
theorem dimGt_iff_codes (Y : Set (ℝ × ℝ)) (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal s < dimH Y ↔
      ∃ d > s, ∀ e : PlaneCode, HasExponent e d → ¬ Y ⊆ limsupSet cell2 e := by
  constructor
  · intro h
    obtain ⟨d, hd0, hd1, hd2⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have hsd : s < d := by
      by_contra hc; push Not at hc
      exact absurd hd1 (not_lt.mpr (ENNReal.ofReal_le_ofReal hc))
    refine ⟨d, hsd, fun e he hsub => ?_⟩
    have := (dimH_mono hsub).trans (dimH_plane_code_le e d (by linarith) he)
    exact absurd hd2 (not_lt.mpr this)
  · rintro ⟨d, hd, hno⟩
    by_contra hle; push Not at hle
    obtain ⟨e, he, hsub⟩ := code_of_dimH_lt_plane Y d (by linarith)
      (lt_of_le_of_lt hle (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hd, by linarith⟩))
    exact hno e he hsub

end

end E1154
