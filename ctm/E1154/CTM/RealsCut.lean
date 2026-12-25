import Mathlib

/-!
# Cut codes of real numbers (WP1, generic; destined for `Javilop/lean-forcing-toolkit`)

A real number `x` is coded by its *cut*, the set of dyadic triples `(a, b, n)` with
`(a - b) / 2^n < x`. Distinct reals have distinct cuts (`cut_injective`), so every real has
exactly one code; there are no double binary expansions. Triples of naturals are numbered by
`Nat.pair` both by Mathlib's `Encodable (α × β)` and by `FilterMiller.Coded (α × β)` of
DRMacIver/topology-by-example, so a cut is a subset of `ω`, i.e. a real of a transitive model
in that library (see `E1154.CTM.Reals`).

Order and the ring operations of dyadic triples reduce to arithmetic on `ℕ` (`dy_lt_iff`,
`dyAdd`, `dyMul`, `dyNeg`), and the cuts of `x + y`, `-x`, `x * y` are first-order in the cuts
of `x` and `y` with quantifiers over triples only (`cut_add`, `cut_neg`, `cut_mul`). This is
what makes `+`, `-` and `·` absolute between a transitive model and the universe.

**Search record (25 Dec 2026).** Mathlib (`fc4f59e`, `d747d52`) has Dedekind cuts only as an
order-theoretic construction (`Mathlib.Order.Completion`, `Mathlib.Order.Concept`) and the
binary expansion `Real.ofDigits`, with no coding of reals by sets of naturals and no arithmetic
characterisation of the operations. DRMacIver/topology-by-example@`bc1c08a` represents reals of
a model as sets of naturals (`FilterMiller.Real`, `PartitionTight.reals`) with no map to `ℝ`.
xccElephant/zfc-forcing-lean has internal reals for general models
(`Erdos1127/Internal/Reals.lean`, `CompleteOrderedFieldM`), not tied to Mathlib's `ℝ`.
`gh search code --language lean`: "dyadic cut", "cut code real", "Dedekind cut sSup dyadic",
"lower cut real encode" give no reusable match.
-/

open Set

namespace ForcingToolkit.CTM

noncomputable section

/-- The dyadic rational `(a - b) / 2^n` named by the triple `(a, b, n)`. -/
def dy (t : ℕ × ℕ × ℕ) : ℝ := ((t.1 : ℝ) - t.2.1) / 2 ^ t.2.2

/-- The cut code of a real: the dyadic triples below it. -/
def cut (x : ℝ) : Set (ℕ × ℕ × ℕ) := {t | dy t < x}

/-- The real read from a set of triples: the supremum of their values
(a junk value when the set is empty or unbounded). -/
def cutVal (T : Set (ℕ × ℕ × ℕ)) : ℝ := sSup (dy '' T)

@[simp] theorem mem_cut {x : ℝ} {t : ℕ × ℕ × ℕ} : t ∈ cut x ↔ dy t < x := Iff.rfl

/-- The triple naming `j / 2^n` for an integer `j`. -/
def ofInt (j : ℤ) (n : ℕ) : ℕ × ℕ × ℕ := (j.toNat, (-j).toNat, n)

theorem dy_ofInt (j : ℤ) (n : ℕ) : dy (ofInt j n) = (j : ℝ) / 2 ^ n := by
  unfold dy ofInt
  congr 1
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_sub_toNat_neg j)
  simp only [Int.cast_sub, Int.cast_natCast] at h
  exact h

/-- Dyadic rationals are dense. -/
theorem exists_dy_btwn {x y : ℝ} (h : x < y) : ∃ t, x < dy t ∧ dy t < y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨ofInt (⌊x * 2 ^ n⌋ + 1) n, ?_, ?_⟩
  · rw [dy_ofInt, lt_div_iff₀ h2]
    push_cast
    exact Int.lt_floor_add_one _
  · rw [dy_ofInt, div_lt_iff₀ h2]
    push_cast
    have h3 : (⌊x * 2 ^ n⌋ : ℝ) ≤ x * 2 ^ n := Int.floor_le _
    have h4 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith

theorem exists_dy_lt (x : ℝ) : ∃ t, dy t < x := by
  obtain ⟨t, -, ht⟩ := exists_dy_btwn (sub_one_lt x)
  exact ⟨t, ht⟩

theorem exists_lt_dy (x : ℝ) : ∃ t, x < dy t := by
  obtain ⟨t, ht, -⟩ := exists_dy_btwn (lt_add_one x)
  exact ⟨t, ht⟩

theorem cut_nonempty (x : ℝ) : (cut x).Nonempty := exists_dy_lt x

/-- Reading the cut of `x` gives `x`. -/
@[simp] theorem cutVal_cut (x : ℝ) : cutVal (cut x) = x := by
  unfold cutVal
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · obtain ⟨t, ht⟩ := exists_dy_lt x
    exact ⟨dy t, t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht.le
  · intro w hw
    obtain ⟨t, h1, h2⟩ := exists_dy_btwn hw
    exact ⟨dy t, ⟨t, h2, rfl⟩, h1⟩

/-- Every real has exactly one cut code. -/
theorem cut_injective : Function.Injective cut := fun x y h => by
  rw [← cutVal_cut x, h, cutVal_cut]

theorem cut_inj {x y : ℝ} : cut x = cut y ↔ x = y := cut_injective.eq_iff

/-- `x ≤ y` iff the cut of `x` is contained in the cut of `y`. -/
theorem cut_subset_cut {x y : ℝ} : cut x ⊆ cut y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨t, h1, h2⟩ := exists_dy_btwn hlt
    exact absurd (h h2) (not_lt.mpr h1.le)
  · intro h t ht
    exact lt_of_lt_of_le ht h

/-- `x < y` iff some triple lies in the cut of `y` and not in the cut of `x`. -/
theorem lt_iff_exists_cut {x y : ℝ} : x < y ↔ ∃ t, t ∈ cut y ∧ t ∉ cut x := by
  constructor
  · intro h
    obtain ⟨t, h1, h2⟩ := exists_dy_btwn h
    exact ⟨t, h2, not_lt.mpr h1.le⟩
  · rintro ⟨t, h1, h2⟩
    exact lt_of_le_of_lt (not_lt.mp h2) h1

/-! ## Arithmetic of triples on `ℕ` -/

/-- Comparison of dyadic triples is arithmetic on `ℕ`. -/
theorem dy_lt_iff (t s : ℕ × ℕ × ℕ) :
    dy t < dy s ↔ t.1 * 2 ^ s.2.2 + s.2.1 * 2 ^ t.2.2 < s.1 * 2 ^ t.2.2 + t.2.1 * 2 ^ s.2.2 := by
  unfold dy
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem dy_le_iff (t s : ℕ × ℕ × ℕ) :
    dy t ≤ dy s ↔ t.1 * 2 ^ s.2.2 + s.2.1 * 2 ^ t.2.2 ≤ s.1 * 2 ^ t.2.2 + t.2.1 * 2 ^ s.2.2 := by
  rw [← not_lt, dy_lt_iff, not_lt]

/-- The sum of two dyadic triples. -/
def dyAdd (t s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1 * 2 ^ s.2.2 + s.1 * 2 ^ t.2.2, t.2.1 * 2 ^ s.2.2 + s.2.1 * 2 ^ t.2.2, t.2.2 + s.2.2)

@[simp] theorem dy_dyAdd (t s : ℕ × ℕ × ℕ) : dy (dyAdd t s) = dy t + dy s := by
  unfold dy dyAdd
  push_cast
  rw [pow_add]
  field_simp
  ring

/-- The product of two dyadic triples. -/
def dyMul (t s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1 * s.1 + t.2.1 * s.2.1, t.1 * s.2.1 + t.2.1 * s.1, t.2.2 + s.2.2)

@[simp] theorem dy_dyMul (t s : ℕ × ℕ × ℕ) : dy (dyMul t s) = dy t * dy s := by
  unfold dy dyMul
  push_cast
  rw [pow_add]
  field_simp
  ring

/-- The negative of a dyadic triple. -/
def dyNeg (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.2.1, t.1, t.2.2)

@[simp] theorem dy_dyNeg (t : ℕ × ℕ × ℕ) : dy (dyNeg t) = - dy t := by
  unfold dy dyNeg
  ring

/-! ## Cuts of sums, negatives and products -/

/-- The cut of a sum, through the cuts of the summands. -/
theorem cut_add (x y : ℝ) :
    cut (x + y) = {r | ∃ t ∈ cut x, ∃ s ∈ cut y, dy r < dy (dyAdd t s)} := by
  ext r
  simp only [mem_cut, mem_ofPred_eq, dy_dyAdd]
  constructor
  · intro h
    obtain ⟨t, ht1, ht2⟩ := exists_dy_btwn (show x - (x + y - dy r) / 2 < x by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_dy_btwn (show y - (x + y - dy r) / 2 < y by linarith)
    exact ⟨t, ht2, s, hs2, by linarith⟩
  · rintro ⟨t, ht, s, hs, h⟩
    linarith

/-- The cut of a negative: the triples strictly below `-s` for some triple `s ≥ x`. -/
theorem cut_neg (x : ℝ) : cut (-x) = {r | ∃ s, s ∉ cut x ∧ dy r < dy (dyNeg s)} := by
  ext r
  simp only [mem_cut, mem_ofPred_eq, dy_dyNeg, not_lt]
  constructor
  · intro h
    obtain ⟨s, h1, h2⟩ := exists_dy_btwn (show x < - dy r by linarith)
    exact ⟨s, h1.le, by linarith⟩
  · rintro ⟨s, hs, h⟩
    linarith

/-- The cut of a product. A dyadic `r` lies below `x * y` iff there are dyadic bounds
`t < x ≤ t'` and `s < y ≤ s'` such that `r` lies below the four corner products. -/
theorem cut_mul (x y : ℝ) :
    cut (x * y) = {r | ∃ t ∈ cut x, ∃ t', t' ∉ cut x ∧ ∃ s ∈ cut y, ∃ s', s' ∉ cut y ∧
      dy r < dy (dyMul t s) ∧ dy r < dy (dyMul t s') ∧ dy r < dy (dyMul t' s) ∧
      dy r < dy (dyMul t' s')} := by
  ext r
  simp only [mem_cut, mem_ofPred_eq, dy_dyMul, not_lt]
  constructor
  · intro h
    set g := x * y - dy r with hg
    have hg0 : 0 < g := by rw [hg]; linarith
    set M := |x| + |y| + 1 with hM
    have hM0 : 0 < M := by positivity
    set e := min 1 (g / (2 * M)) with he
    have he0 : 0 < e := lt_min one_pos (by positivity)
    have he1 : e ≤ 1 := min_le_left _ _
    have he2 : e * M ≤ g / 2 := by
      have : e ≤ g / (2 * M) := min_le_right _ _
      calc e * M ≤ g / (2 * M) * M := by gcongr
        _ = g / 2 := by field_simp
    obtain ⟨t, ht1, ht2⟩ := exists_dy_btwn (show x - e < x by linarith)
    obtain ⟨t', ht1', ht2'⟩ := exists_dy_btwn (show x < x + e by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_dy_btwn (show y - e < y by linarith)
    obtain ⟨s', hs1', hs2'⟩ := exists_dy_btwn (show y < y + e by linarith)
    have key : ∀ a b : ℝ, |a - x| ≤ e → |b - y| ≤ e → dy r < a * b := by
      intro a b ha hb
      have h1 : |a * b - x * y| ≤ e * M := by
        have : a * b - x * y = (a - x) * (b - y) + (a - x) * y + x * (b - y) := by ring
        rw [this]
        calc |(a - x) * (b - y) + (a - x) * y + x * (b - y)|
            ≤ |(a - x) * (b - y)| + |(a - x) * y| + |x * (b - y)| := abs_add_three _ _ _
          _ = |a - x| * |b - y| + |a - x| * |y| + |x| * |b - y| := by
              rw [abs_mul, abs_mul, abs_mul]
          _ ≤ e * e + e * |y| + |x| * e := by gcongr
          _ ≤ e * 1 + e * |y| + |x| * e := by gcongr
          _ = e * M := by rw [hM]; ring
      have := (abs_le.mp h1).1
      linarith
    refine ⟨t, ht2, t', ht1'.le, s, hs2, s', hs1'.le, key _ _ ?_ ?_, key _ _ ?_ ?_,
      key _ _ ?_ ?_, key _ _ ?_ ?_⟩ <;>
    · rw [abs_le]; constructor <;> linarith
  · rintro ⟨t, ht, t', ht', s, hs, s', hs', h1, h2, h3, h4⟩
    have hx1 : dy t ≤ x := ht.le
    have hy1 : dy s ≤ y := hs.le
    -- the minimum of the bilinear map `(a, b) ↦ a * b` on the box is at a corner
    have hlin1 : min (dy t * y) (dy t' * y) ≤ x * y := by
      rcases le_total 0 y with hy0 | hy0
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    have hc1 : min (dy t * dy s) (dy t * dy s') ≤ dy t * y := by
      rcases le_total 0 (dy t) with h0 | h0
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    have hc2 : min (dy t' * dy s) (dy t' * dy s') ≤ dy t' * y := by
      rcases le_total 0 (dy t') with h0 | h0
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    rcases min_le_iff.mp hlin1 with hm | hm
    · rcases min_le_iff.mp hc1 with hc | hc <;> linarith
    · rcases min_le_iff.mp hc2 with hc | hc <;> linarith

/-! ## Cuts of rationals and of inverses -/

/-- The cut of a rational `a / d` (`a = a⁺ - a⁻`, `d > 0`) is arithmetic on `ℕ`. -/
theorem cut_ratCast (q : ℚ) : cut (q : ℝ) = {t | t.1 * q.den + (-q.num).toNat * 2 ^ t.2.2 <
    q.num.toNat * 2 ^ t.2.2 + t.2.1 * q.den} := by
  ext t
  simp only [mem_cut, mem_ofPred_eq]
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have h2 : (0 : ℝ) < 2 ^ t.2.2 := by positivity
  have hq : (q : ℝ) = ((q.num.toNat : ℝ) - ((-q.num).toNat : ℝ)) / q.den := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_sub_toNat_neg q.num)
    simp only [Int.cast_sub, Int.cast_natCast] at h
    rw [h]
    exact_mod_cast (Rat.num_div_den q).symm
  rw [hq, dy, div_lt_div_iff₀ h2 hd, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- The value of a triple is below `1`: arithmetic on `ℕ`. -/
theorem dy_lt_one_iff (t : ℕ × ℕ × ℕ) : dy t < 1 ↔ t.1 < 2 ^ t.2.2 + t.2.1 := by
  unfold dy
  rw [div_lt_one (by positivity), ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- The value of a triple is at most `0`: arithmetic on `ℕ`. -/
theorem dy_nonpos_iff (t : ℕ × ℕ × ℕ) : dy t ≤ 0 ↔ t.1 ≤ t.2.1 := by
  unfold dy
  rw [div_nonpos_iff]
  have h2 : (0 : ℝ) < 2 ^ t.2.2 := by positivity
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_le.mpr h2)
    · exact_mod_cast sub_nonpos.mp h
  · intro h
    exact Or.inr ⟨sub_nonpos.mpr (by exact_mod_cast h), h2.le⟩

/-- The cut of the inverse of a positive real, through the cut of the real: `r < 1/x` iff
`r ≤ 0` or `r * s < 1` for some dyadic `s ≥ x`. -/
theorem cut_inv_of_pos {x : ℝ} (hx : 0 < x) :
    cut x⁻¹ = {r | dy r ≤ 0 ∨ ∃ s, s ∉ cut x ∧ dy (dyMul r s) < 1} := by
  ext r
  simp only [mem_cut, mem_ofPred_eq, dy_dyMul, not_lt]
  constructor
  · intro h
    by_cases hr : dy r ≤ 0
    · exact Or.inl hr
    · push Not at hr
      right
      -- `x < 1 / r`: a dyadic between
      have hlt : x < (dy r)⁻¹ := by
        rw [lt_inv_comm₀ hx hr]
        exact h
      obtain ⟨s, h1, h2⟩ := exists_dy_btwn hlt
      refine ⟨s, h1.le, ?_⟩
      calc dy r * dy s < dy r * (dy r)⁻¹ := mul_lt_mul_of_pos_left h2 hr
        _ = 1 := mul_inv_cancel₀ hr.ne'
  · rintro (hr | ⟨s, hs, h⟩)
    · exact lt_of_le_of_lt hr (inv_pos.mpr hx)
    · by_cases hr : dy r ≤ 0
      · exact lt_of_le_of_lt hr (inv_pos.mpr hx)
      · push Not at hr
        have hrx : dy r * x < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs hr.le) h
        rw [inv_eq_one_div]
        exact (lt_div_iff₀ hx).mpr hrx

/-! ## Binary digit sets (the `Real.ofDigits` bridge) -/

/-- The real in `[0,1]` with binary digits given by `A ⊆ ℕ`:
`∑_{n ∈ A} 2^{-(n+1)}`, as Mathlib's `Real.ofDigits` in base 2. -/
def binVal (A : Set ℕ) : ℝ := by
  classical exact Real.ofDigits (b := 2) (fun n => if n ∈ A then 1 else 0)

/-- The numerator of the `n`-th partial sum: `∑_{k < n, k ∈ A} 2^{n-1-k}`, by recursion. -/
def binNum (A : Set ℕ) : ℕ → ℕ := by
  classical exact fun n => Nat.rec 0 (fun k v => 2 * v + if k ∈ A then 1 else 0) n

end

end ForcingToolkit.CTM
