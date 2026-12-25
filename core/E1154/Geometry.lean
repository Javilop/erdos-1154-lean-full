import Mathlib
import E1154.Marking

/-!
# Lemma 5: the two-hit bound

For a separated pair of inputs in bucket `j` (with `m = ⌊q^j⌋`), the parameters
`y` for which both inputs pass the test meet at most `2^{bm}` squares of level `m`,
for `m` large. Every pair of witnessing cells confines `y` to a parallelogram whose
two coordinates vary by at most `2L/s`, where `L = (2C+3)/2^m` and `s ≥ 2^{-εm}/2`
is the separation.
-/

open Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

/-- A finite set of integers of diameter at most `D` has at most `D + 1` elements. -/
theorem int_card_diam (S : Finset ℤ) (D : ℕ) (h : ∀ a ∈ S, ∀ b ∈ S, a - b ≤ D) :
    S.card ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  set a0 := S.min' hS
  have hsub : S ⊆ Finset.Icc a0 (a0 + D) := by
    intro a ha
    rw [Finset.mem_Icc]
    exact ⟨S.min'_le a ha, by have := h a ha a0 (S.min'_mem hS); omega⟩
  calc S.card ≤ (Finset.Icc a0 (a0 + D)).card := Finset.card_le_card hsub
    _ = D + 1 := by rw [Int.card_Icc]; omega

/-- Polynomials are eventually below exponentials. -/
theorem eventually_poly_le_exp (A c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, A * ((m : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (c * m) := by
  have hr : (1 : ℝ) < 2 ^ c := Real.one_lt_rpow (by norm_num) hc
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have h2 := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * (|A| + 1)) by positivity))
  filter_upwards [h2, eventually_ge_atTop 1] with m hm hm1
  have hpow : (2 : ℝ) ^ (c * m) = (2 ^ c) ^ m := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hpow]
  have hrm : 0 < ((2 : ℝ) ^ c) ^ m := by positivity
  rw [div_lt_iff₀ hrm] at hm
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hA : A ≤ |A| := le_abs_self A
  have h4 : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
  have hA1 : 0 < |A| + 1 := by positivity
  calc A * ((m : ℝ) + 1) ^ 2 ≤ (|A| + 1) * ((m : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (|A| + 1) * (4 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h4 hA1.le
    _ = 4 * (|A| + 1) * (m : ℝ) ^ 2 := by ring
    _ ≤ ((2 : ℝ) ^ c) ^ m := by
        have := hm
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at this
        linarith

namespace Setup

variable {I : Type} [LinearOrder I] (P : Setup I)

/-- The witnesses of the test at bucket `j`: a level `n ∈ [m, m')` and a cell of `c n`. -/
def wit (j : ℕ) : Finset (Σ _ : ℕ, ℤ) := (Finset.Ico (P.bs j) (P.bs (j + 1))).sigma P.c

/-- `y` passes the test at input `x` through the witness `w`. -/
def WitAt (j : ℕ) (x : ℝ) (y : ℝ × ℝ) (w : Σ _ : ℕ, ℤ) : Prop :=
  ∃ z ∈ cell1 w.1 w.2, |y.1 * x + y.2 - z| ≤ (P.C + 1) / 2 ^ P.bs j

theorem testAt_wit {j : ℕ} {y : ℝ × ℝ} {x : ℝ} (h : P.testAt j y x) :
    ∃ w ∈ P.wit j, P.WitAt j x y w := by
  obtain ⟨n, h1, h2, z, hz, hd⟩ := h
  simp only [unionAt, Set.mem_iUnion] at hz
  obtain ⟨k, hk, hzk⟩ := hz
  exact ⟨⟨n, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hk⟩, z, hzk, hd⟩

theorem wit_close {j : ℕ} {x : ℝ} {y y' : ℝ × ℝ} {w : Σ _ : ℕ, ℤ} (hw : w ∈ P.wit j)
    (h : P.WitAt j x y w) (h' : P.WitAt j x y' w) :
    |(y.1 * x + y.2) - (y'.1 * x + y'.2)| ≤ (2 * P.C + 3) / 2 ^ P.bs j := by
  obtain ⟨z, hz, hd⟩ := h
  obtain ⟨z', hz', hd'⟩ := h'
  have hn : P.bs j ≤ w.1 := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hw).1).1
  have h2n : (0 : ℝ) < 2 ^ w.1 := by positivity
  have h2m : (0 : ℝ) < 2 ^ P.bs j := by positivity
  have hzz : |z - z'| ≤ 1 / 2 ^ P.bs j := by
    have e1 := hz.1; have e2 := hz.2; have e3 := hz'.1; have e4 := hz'.2
    have hle : 1 / (2 : ℝ) ^ w.1 ≤ 1 / 2 ^ P.bs j :=
      one_div_le_one_div_of_le h2m (pow_le_pow_right₀ (by norm_num) hn)
    have hw1 : ((w.2 : ℝ) + 1) / 2 ^ w.1 - (w.2 : ℝ) / 2 ^ w.1 = 1 / 2 ^ w.1 := by ring
    rw [abs_le]; constructor <;> linarith
  have : (2 * P.C + 3) / 2 ^ P.bs j = (P.C + 1) / 2 ^ P.bs j + 1 / 2 ^ P.bs j +
      (P.C + 1) / 2 ^ P.bs j := by ring
  rw [this]
  calc |(y.1 * x + y.2) - (y'.1 * x + y'.2)|
      = |(y.1 * x + y.2 - z) + (z - z') - (y'.1 * x + y'.2 - z')| := by ring_nf
    _ ≤ |(y.1 * x + y.2 - z) + (z - z')| + |y'.1 * x + y'.2 - z'| := abs_sub _ _
    _ ≤ |y.1 * x + y.2 - z| + |z - z'| + |y'.1 * x + y'.2 - z'| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- Two constraints with separated slopes confine both coordinates. -/
theorem coord_close {x1 x2 s L : ℝ} {y y' : ℝ × ℝ} (hx1 : 0 ≤ x1) (hx1' : x1 ≤ 1)
    (hx2 : 0 ≤ x2) (hx2' : x2 ≤ 1) (hs : 0 < s) (hsep : s ≤ |x1 - x2|)
    (h1 : |(y.1 * x1 + y.2) - (y'.1 * x1 + y'.2)| ≤ L)
    (h2 : |(y.1 * x2 + y.2) - (y'.1 * x2 + y'.2)| ≤ L) :
    |y.1 - y'.1| ≤ 2 * L / s ∧ |y.2 - y'.2| ≤ 2 * L / s := by
  have hd : 0 < |x1 - x2| := lt_of_lt_of_le hs hsep
  constructor
  · have key : |y.1 - y'.1| * |x1 - x2| ≤ 2 * L := by
      rw [← abs_mul]
      have : (y.1 - y'.1) * (x1 - x2) = ((y.1 * x1 + y.2) - (y'.1 * x1 + y'.2)) -
          ((y.1 * x2 + y.2) - (y'.1 * x2 + y'.2)) := by ring
      rw [this]
      calc _ ≤ |(y.1 * x1 + y.2) - (y'.1 * x1 + y'.2)| +
            |(y.1 * x2 + y.2) - (y'.1 * x2 + y'.2)| := abs_sub _ _
        _ ≤ L + L := add_le_add h1 h2
        _ = 2 * L := by ring
    rw [le_div_iff₀ hs]
    calc |y.1 - y'.1| * s ≤ |y.1 - y'.1| * |x1 - x2| :=
          mul_le_mul_of_nonneg_left hsep (abs_nonneg _)
      _ ≤ _ := key
  · have key : |y.2 - y'.2| * |x1 - x2| ≤ 2 * L := by
      rw [← abs_mul]
      have : (y.2 - y'.2) * (x1 - x2) = x1 * ((y.1 * x2 + y.2) - (y'.1 * x2 + y'.2)) -
          x2 * ((y.1 * x1 + y.2) - (y'.1 * x1 + y'.2)) := by ring
      rw [this]
      calc _ ≤ |x1 * ((y.1 * x2 + y.2) - (y'.1 * x2 + y'.2))| +
            |x2 * ((y.1 * x1 + y.2) - (y'.1 * x1 + y'.2))| := abs_sub _ _
        _ = x1 * |(y.1 * x2 + y.2) - (y'.1 * x2 + y'.2)| +
            x2 * |(y.1 * x1 + y.2) - (y'.1 * x1 + y'.2)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hx1, abs_of_nonneg hx2]
        _ ≤ 1 * L + 1 * L := by
            have hL : 0 ≤ L := le_trans (abs_nonneg _) h1
            gcongr
        _ = 2 * L := by ring
    rw [le_div_iff₀ hs]
    calc |y.2 - y'.2| * s ≤ |y.2 - y'.2| * |x1 - x2| :=
          mul_le_mul_of_nonneg_left hsep (abs_nonneg _)
      _ ≤ _ := key

/-- Squares through two points whose coordinate differs by at most `Δ`. -/
theorem sq_diff {m : ℕ} {u u' Δ : ℝ} {a a' : ℤ} (hΔ : 0 ≤ Δ) (hu : u ∈ cell1 m a)
    (hu' : u' ∈ cell1 m a') (h : |u - u'| ≤ Δ) :
    a - a' ≤ ((⌊Δ * (2 : ℝ) ^ m⌋₊ + 1 : ℕ) : ℤ) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have e1 : (a : ℝ) ≤ u * 2 ^ m := by have := hu.1; rwa [div_le_iff₀ h2] at this
  have e2 : u' * 2 ^ m ≤ (a' : ℝ) + 1 := by have := hu'.2; rwa [le_div_iff₀ h2] at this
  have e3 : (u - u') * 2 ^ m ≤ Δ * 2 ^ m :=
    mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) h) h2.le
  have e4 : Δ * 2 ^ m < (⌊Δ * (2 : ℝ) ^ m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have e5 : ((a - a' : ℤ) : ℝ) < (((⌊Δ * (2 : ℝ) ^ m⌋₊ : ℕ) : ℤ) : ℝ) + 2 := by
    rw [Int.cast_sub, Int.cast_natCast]
    nlinarith
  have e6 : a - a' < ((⌊Δ * (2 : ℝ) ^ m⌋₊ : ℕ) : ℤ) + 2 := by exact_mod_cast e5
  push_cast
  omega

/-- The separation of a mesh pair, and its inputs lie in `[0,1]`. -/
theorem meshPairs_spec {j : ℕ} {a : ℕ × ℕ} (ha : a ∈ P.meshPairs j) :
    (0 : ℝ) ≤ a.1 / 2 ^ P.prec j ∧ (a.1 : ℝ) / 2 ^ P.prec j ≤ 1 ∧
    (0 : ℝ) ≤ a.2 / 2 ^ P.prec j ∧ (a.2 : ℝ) / 2 ^ P.prec j ≤ 1 ∧
    (2 : ℝ) ^ (-(P.eps * P.bs j)) / 2 ≤ |(a.1 : ℝ) / 2 ^ P.prec j - a.2 / 2 ^ P.prec j| := by
  unfold meshPairs at ha
  obtain ⟨hr, hsep⟩ := Finset.mem_filter.mp ha
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hr
  have h1' : a.1 ≤ 2 ^ P.prec j := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
  have h2' : a.2 ≤ 2 ^ P.prec j := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
  have hp : (0 : ℝ) < 2 ^ P.prec j := by positivity
  refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; exact_mod_cast h1'
  · rw [div_le_one hp]; exact_mod_cast h2'
  · rw [← sub_div, abs_div, abs_of_pos hp]; exact hsep

/-- Per pair of witnesses, the number of squares. -/
theorem card_per_wit (j : ℕ) (a : ℕ × ℕ) (ha : a ∈ P.meshPairs j) (w : (Σ _ : ℕ, ℤ) × (Σ _ : ℕ, ℤ))
    (hw : w.1 ∈ P.wit j ∧ w.2 ∈ P.wit j) :
    ((((P.sqBox (P.bs j)).filter fun Qd => ∃ y ∈ cell2 (P.bs j) Qd,
      P.WitAt j (a.1 / 2 ^ P.prec j) y w.1 ∧ P.WitAt j (a.2 / 2 ^ P.prec j) y w.2).card : ℕ) : ℝ) ≤
      (8 * (2 * P.C + 3) * 2 ^ (P.eps * P.bs j)) ^ 2 := by
  set m := P.bs j
  obtain ⟨hx1, hx1', hx2, hx2', hsep⟩ := P.meshPairs_spec ha
  set x1 : ℝ := a.1 / 2 ^ P.prec j
  set x2 : ℝ := a.2 / 2 ^ P.prec j
  set s : ℝ := (2 : ℝ) ^ (-(P.eps * m)) / 2
  set L : ℝ := (2 * P.C + 3) / 2 ^ m
  have hs : 0 < s := by positivity
  have hC := P.hC
  have hL : 0 ≤ L := by positivity
  set Δ : ℝ := 2 * L / s
  have hΔ : 0 ≤ Δ := by positivity
  set F := (P.sqBox m).filter fun Qd => ∃ y ∈ cell2 m Qd,
      P.WitAt j x1 y w.1 ∧ P.WitAt j x2 y w.2
  have hclose : ∀ Qd ∈ F, ∀ Qd' ∈ F, Qd.1 - Qd'.1 ≤ ((⌊Δ * (2 : ℝ) ^ m⌋₊ + 1 : ℕ) : ℤ) ∧
      Qd.2 - Qd'.2 ≤ ((⌊Δ * (2 : ℝ) ^ m⌋₊ + 1 : ℕ) : ℤ) := by
    intro Qd hQ Qd' hQ'
    obtain ⟨y, hy, hw1, hw2⟩ := (Finset.mem_filter.mp hQ).2
    obtain ⟨y', hy', hw1', hw2'⟩ := (Finset.mem_filter.mp hQ').2
    have c1 := P.wit_close hw.1 hw1 hw1'
    have c2 := P.wit_close hw.2 hw2 hw2'
    obtain ⟨d1, d2⟩ := coord_close hx1 hx1' hx2 hx2' hs hsep c1 c2
    exact ⟨sq_diff hΔ hy.1 hy'.1 d1, sq_diff hΔ hy.2 hy'.2 d2⟩
  have hF : F ⊆ (F.image Prod.fst) ×ˢ (F.image Prod.snd) := by
    intro Qd hQ
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hQ, Finset.mem_image_of_mem _ hQ⟩
  have hc1 : (F.image Prod.fst).card ≤ (⌊Δ * (2 : ℝ) ^ m⌋₊ + 1) + 1 := by
    apply int_card_diam
    intro u hu v hv
    obtain ⟨Qd, hQ, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨Qd', hQ', rfl⟩ := Finset.mem_image.mp hv
    exact (hclose Qd hQ Qd' hQ').1
  have hc2 : (F.image Prod.snd).card ≤ (⌊Δ * (2 : ℝ) ^ m⌋₊ + 1) + 1 := by
    apply int_card_diam
    intro u hu v hv
    obtain ⟨Qd, hQ, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨Qd', hQ', rfl⟩ := Finset.mem_image.mp hv
    exact (hclose Qd hQ Qd' hQ').2
  have hcard : F.card ≤ ((⌊Δ * (2 : ℝ) ^ m⌋₊ + 1) + 1) ^ 2 := by
    calc F.card ≤ _ := Finset.card_le_card hF
      _ = (F.image Prod.fst).card * (F.image Prod.snd).card := Finset.card_product _ _
      _ ≤ ((⌊Δ * (2 : ℝ) ^ m⌋₊ + 1) + 1) * ((⌊Δ * (2 : ℝ) ^ m⌋₊ + 1) + 1) := Nat.mul_le_mul hc1 hc2
      _ = _ := by ring
  -- `Δ 2^m = 4 (2C+3) 2^{εm}`
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hE : Δ * 2 ^ m = 4 * (2 * P.C + 3) * 2 ^ (P.eps * m) := by
    have hneg : (2 : ℝ) ^ (-(P.eps * m)) * 2 ^ (P.eps * m) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hpos : (0 : ℝ) < 2 ^ (P.eps * m) := by positivity
    simp only [Δ, L, s]
    rw [Real.rpow_neg (by norm_num)]
    field_simp
    norm_num
  have hge : (1 : ℝ) ≤ 2 ^ (P.eps * m) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg P.eps_pos.le (Nat.cast_nonneg _))
  have hfl : ((⌊Δ * (2 : ℝ) ^ m⌋₊ : ℕ) : ℝ) ≤ Δ * 2 ^ m := Nat.floor_le (by positivity)
  calc ((F.card : ℕ) : ℝ) ≤ (((⌊Δ * (2 : ℝ) ^ m⌋₊ + 1) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard
    _ ≤ (4 * (2 * P.C + 3) * 2 ^ (P.eps * m) + 2) ^ 2 := by
        push_cast
        apply pow_le_pow_left₀ (by positivity)
        linarith
    _ ≤ _ := by
        gcongr
        nlinarith

/-- The witnesses are at most `m' 2^{t m'}`. -/
theorem card_wit (j : ℕ) (hm : 1 ≤ P.bs j) :
    ((P.wit j).card : ℝ) ≤ P.bs (j + 1) * 2 ^ (P.t * P.bs (j + 1)) := by
  unfold wit
  rw [Finset.card_sigma]
  push_cast
  calc ∑ n ∈ Finset.Ico (P.bs j) (P.bs (j + 1)), ((P.c n).card : ℝ)
      ≤ ∑ _n ∈ Finset.Ico (P.bs j) (P.bs (j + 1)), (2 : ℝ) ^ (P.t * P.bs (j + 1)) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        calc ((P.c n).card : ℝ) ≤ 2 ^ (P.t * n) := P.hc n (by omega)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast h2.le) P.ht.le)
    _ = ((P.bs (j + 1) - P.bs j : ℕ) : ℝ) * 2 ^ (P.t * P.bs (j + 1)) := by simp
    _ ≤ _ := by
        gcongr
        exact_mod_cast Nat.sub_le _ _

theorem bs_succ_le (j : ℕ) : (P.bs (j + 1) : ℝ) ≤ P.q * (P.bs j + 1) := by
  unfold bs bucketStart
  have hq := P.q_pos
  calc (⌊P.q ^ (j + 1)⌋₊ : ℝ) ≤ P.q ^ (j + 1) := Nat.floor_le (by positivity)
    _ = P.q * P.q ^ j := by ring
    _ ≤ P.q * (⌊P.q ^ j⌋₊ + 1) :=
        mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le hq.le

/-- Squares meeting a two-hit set. -/
theorem card_twoHit (j : ℕ) (a : ℕ × ℕ) (ha : a ∈ P.meshPairs j) (hm : 1 ≤ P.bs j) :
    ((((P.sqBox (P.bs j)).filter fun Qd =>
      (cell2 (P.bs j) Qd ∩ P.TwoHit j a).Nonempty).card : ℕ) : ℝ) ≤
      ((P.wit j).card : ℝ) ^ 2 * (8 * (2 * P.C + 3) * 2 ^ (P.eps * P.bs j)) ^ 2 := by
  set m := P.bs j
  set W := (P.wit j) ×ˢ (P.wit j)
  set Fw := fun w : (Σ _ : ℕ, ℤ) × (Σ _ : ℕ, ℤ) => (P.sqBox m).filter fun Qd =>
    ∃ y ∈ cell2 m Qd, P.WitAt j (a.1 / 2 ^ P.prec j) y w.1 ∧
      P.WitAt j (a.2 / 2 ^ P.prec j) y w.2
  have hsub : ((P.sqBox m).filter fun Qd => (cell2 m Qd ∩ P.TwoHit j a).Nonempty) ⊆
      W.biUnion Fw := by
    intro Qd hQ
    obtain ⟨hQb, y, hyQ, hyT⟩ := Finset.mem_filter.mp hQ
    obtain ⟨_, h1, h2⟩ := hyT
    obtain ⟨w1, hw1, hy1⟩ := P.testAt_wit h1
    obtain ⟨w2, hw2, hy2⟩ := P.testAt_wit h2
    exact Finset.mem_biUnion.mpr ⟨(w1, w2), Finset.mem_product.mpr ⟨hw1, hw2⟩,
      Finset.mem_filter.mpr ⟨hQb, y, hyQ, hy1, hy2⟩⟩
  calc _ ≤ (((W.biUnion Fw).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ w ∈ W, (Fw w).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ w ∈ W, ((Fw w).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _w ∈ W, (8 * (2 * P.C + 3) * 2 ^ (P.eps * m)) ^ 2 := by
        apply Finset.sum_le_sum
        intro w hw
        exact P.card_per_wit j a ha w (Finset.mem_product.mp hw)
    _ = (W.card : ℝ) * (8 * (2 * P.C + 3) * 2 ^ (P.eps * m)) ^ 2 := by simp
    _ = _ := by rw [Finset.card_product]; push_cast; ring

/-- **Lemma 5.** -/
theorem lemma5 : ∃ M0, ∀ j, M0 ≤ P.bs j → ∀ a ∈ P.meshPairs j,
    ((((P.sqBox (P.bs j)).filter fun Qd =>
      (cell2 (P.bs j) Qd ∩ P.TwoHit j a).Nonempty).card : ℕ) : ℝ) ≤ 2 ^ (P.b * P.bs j) := by
  have hδ := P.δ_pos
  have ht := P.ht
  have hq := P.q_pos
  have hC := P.hC
  set A : ℝ := 64 * P.q ^ 2 * (2 * P.C + 3) ^ 2 * 2 ^ (2 * P.t * P.q)
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    (eventually_poly_le_exp A (5 * P.δ / 16) (by positivity))
  refine ⟨M0 + 1, fun j hj a ha => ?_⟩
  set m := P.bs j
  have hm1 : 1 ≤ m := by omega
  have h1 := P.card_twoHit j a ha hm1
  have h2 := P.card_wit j hm1
  have h3 := P.bs_succ_le j
  have h4 := hM0 m (by omega)
  set m' := P.bs (j + 1)
  have hm'0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ (P.wit j).card := Nat.cast_nonneg _
  have hpow1 : (2 : ℝ) ^ (P.t * m') ≤ 2 ^ (P.t * P.q * (m + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hW : ((P.wit j).card : ℝ) ≤ P.q * (m + 1) * 2 ^ (P.t * P.q * (m + 1)) := by
    calc _ ≤ _ := h2
      _ ≤ P.q * (m + 1) * 2 ^ (P.t * P.q * (m + 1)) := by gcongr
  have hexp : P.b * m = P.t * P.q * (m + 1) + P.t * P.q * (m + 1) + P.eps * m + P.eps * m +
      5 * P.δ / 16 * m + (-(2 * P.t * P.q)) := by
    have := P.two_q_t
    unfold b eps
    nlinarith
  have hsplit : (2 : ℝ) ^ (P.b * m) = 2 ^ (P.t * P.q * (m + 1)) * 2 ^ (P.t * P.q * (m + 1)) *
      2 ^ (P.eps * m) * 2 ^ (P.eps * m) * 2 ^ (5 * P.δ / 16 * m) * 2 ^ (-(2 * P.t * P.q)) := by
    rw [hexp]
    simp only [Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
  have hinv : (2 : ℝ) ^ (2 * P.t * P.q) * 2 ^ (-(2 * P.t * P.q)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hT : (0 : ℝ) < 2 ^ (P.t * P.q * (m + 1)) := by positivity
  have hE : (0 : ℝ) < 2 ^ (P.eps * m) := by positivity
  have hN : (0 : ℝ) < 2 ^ (-(2 * P.t * P.q)) := by positivity
  calc _ ≤ _ := h1
    _ ≤ (P.q * (m + 1) * 2 ^ (P.t * P.q * (m + 1))) ^ 2 *
        (8 * (2 * P.C + 3) * 2 ^ (P.eps * m)) ^ 2 := by gcongr
    _ = (A * ((m : ℝ) + 1) ^ 2) * (2 ^ (P.t * P.q * (m + 1)) * 2 ^ (P.t * P.q * (m + 1)) *
        2 ^ (P.eps * m) * 2 ^ (P.eps * m) * 2 ^ (-(2 * P.t * P.q))) := by
        simp only [A]
        have : (2 : ℝ) ^ (2 * P.t * P.q) * 2 ^ (-(2 * P.t * P.q)) = 1 := hinv
        linear_combination (P.q ^ 2 * (↑m + 1) ^ 2 * 64 * (2 * P.C + 3) ^ 2 *
          (2 ^ (P.t * P.q * (↑m + 1))) ^ 2 * (2 ^ (P.eps * ↑m)) ^ 2) * (-this) +
          (P.q ^ 2 * (↑m + 1) ^ 2 * 64 * (2 * P.C + 3) ^ 2 *
          (2 ^ (P.t * P.q * (↑m + 1))) ^ 2 * (2 ^ (P.eps * ↑m)) ^ 2) * 0
    _ ≤ 2 ^ (5 * P.δ / 16 * m) * (2 ^ (P.t * P.q * (m + 1)) * 2 ^ (P.t * P.q * (m + 1)) *
        2 ^ (P.eps * m) * 2 ^ (P.eps * m) * 2 ^ (-(2 * P.t * P.q))) := by
        gcongr
    _ = _ := by rw [hsplit]; ring

/-- The marking bound used by the exceptions. -/
theorem mark_bound : ∃ M0, ∀ j, M0 ≤ P.bs j → ∀ I0 ⊆ P.meshPairs j,
    ((P.Mark j I0).card : ℝ) ≤ 2 ^ (P.b' * P.bs j) := by
  obtain ⟨M0, hM0⟩ := P.lemma5
  refine ⟨M0, fun j hj I0 hI0 => ?_⟩
  set m := P.bs j
  have hM : ∀ a ∈ I0, ((P.sqBox m).filter fun Qd =>
      (cell2 m Qd ∩ P.TwoHit j a).Nonempty).card ≤ ⌊(2 : ℝ) ^ (P.b * m)⌋₊ :=
    fun a ha => Nat.le_floor (hM0 j hj a (hI0 ha))
  have h := P.mark_card j I0 _ hM
  have hd : ((P.dm m : ℕ) : ℝ) ≤ 2 ^ ((P.b' - P.b) * m) := Nat.floor_le (by positivity)
  have hf : ((⌊(2 : ℝ) ^ (P.b * m)⌋₊ : ℕ) : ℝ) ≤ 2 ^ (P.b * m) := Nat.floor_le (by positivity)
  calc ((P.Mark j I0).card : ℝ) ≤ ((P.dm m * ⌊(2 : ℝ) ^ (P.b * m)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = (P.dm m : ℝ) * (⌊(2 : ℝ) ^ (P.b * m)⌋₊ : ℝ) := by push_cast; ring
    _ ≤ 2 ^ ((P.b' - P.b) * m) * 2 ^ (P.b * m) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf

end Setup

end

end E1154
