import E1154.CTM.CutArith
import E1154.Tables

/-!
# Binary digits of a real in `[0,1)`, their value and their arithmetical definition (WP3b)

The reading of the input real in §4 is a sequence of binary digits (`E1154.Reading`, whose value
is `∑ d_j 2^{-(j+1)}`, `Reading.val`). For the generic real `x` of the iteration these digits are
the binary digits of `x`, read off its dyadic cut:

* `digitOf x j`: the digit `j` of `x`, the parity of `⌊2^{j+1} x⌋₊`;
* `sum_range_digitOf`, `tsum_digitOf`: for `0 ≤ x` the partial sums are `⌊2^n x⌋₊ / 2^n - ⌊x⌋₊`,
  and for `0 ≤ x < 1` the digits sum to `x`; `reading_val_eq`: a reading whose digits are those of
  `x` has value `x`;
* `BinOneC`, `BinDigitC`: the digits from a cut oracle (`IsCutCode`, `CutArith.lean`), uniformly
  arithmetical (`arith_binOneC`, `arith_binDigitC`) and correct on cut codes of reals `x ≥ 0`
  (`binOneC_iff`, `binDigitC_iff`). `BinDigitC i O (j, b)` is the graph of a function from `ℕ` to
  `{0, 1}` for every oracle, cut code or not (`binDigitC_total`, `binDigitC_unique`); this is what
  makes the digit name of the generic extension total (`ctm/E1154/CTM/DigitName.lean`).

Search record (26 Dec 2026): Mathlib (`fc4f59e`, `d747d52`) `Analysis/Real/OfDigits.lean`
(`Real.digits`, `Real.ofDigits`, `Real.ofDigits_digits`: base-`b` digits in `Fin b`, summed through
`ofDigitsTerm`) is the same expansion in another form; the statements here are in the form of
core's `Reading.val` (`bit`, `(1/2)^(j+1)`) and of the cut oracle, so the short direct proof is
used instead of a conversion. This repository: core `Tables.lean` (`bit`, `Reading.val`,
`Reading.trunc`), `CutArith.lean` (`IsCutCode`, `dyv`, `dltC`, `exists_dyv_btwn`),
`RowCodeGen.lean` (`DigitC`: the digit code of a reading given by tables, a different object;
hence the names `BinOneC`, `BinDigitC` here).
-/

namespace E1154.CTM

open Filter Topology E1154

noncomputable section

/-! ## Digits and their value -/

/-- The binary digit `j` of `x` (the digit of weight `2^{-(j+1)}`): the parity of
`⌊2^{j+1} x⌋₊`. -/
def digitOf (x : ℝ) (j : ℕ) : Bool := decide (⌊2 ^ (j + 1) * x⌋₊ % 2 = 1)

theorem bit_digitOf (x : ℝ) (j : ℕ) :
    bit (digitOf x j) = ((⌊2 ^ (j + 1) * x⌋₊ % 2 : ℕ) : ℝ) := by
  unfold digitOf bit
  rcases Nat.mod_two_eq_zero_or_one ⌊2 ^ (j + 1) * x⌋₊ with h | h <;> simp [h]

/-- Doubling and the floor: `⌊2 y⌋₊ = 2 ⌊y⌋₊ + (⌊2 y⌋₊ mod 2)` for `y ≥ 0`. -/
theorem floor_two_mul_eq {y : ℝ} (hy : 0 ≤ y) : ⌊2 * y⌋₊ = 2 * ⌊y⌋₊ + ⌊2 * y⌋₊ % 2 := by
  have h1 : 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le hy]
  have h2 : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith [Nat.lt_floor_add_one y]
  omega

/-- The partial sums of the digits: `∑_{j<n} d_j 2^{-(j+1)} = ⌊2^n x⌋₊ / 2^n - ⌊x⌋₊`. -/
theorem sum_range_digitOf {x : ℝ} (h0 : 0 ≤ x) (n : ℕ) :
    ∑ j ∈ Finset.range n, bit (digitOf x j) * (1 / 2 : ℝ) ^ (j + 1) =
      (⌊2 ^ n * x⌋₊ : ℝ) / 2 ^ n - ⌊x⌋₊ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, bit_digitOf]
    have e2 : (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) := by ring
    have hf := floor_two_mul_eq (by positivity : (0 : ℝ) ≤ 2 ^ n * x)
    rw [e2]
    set m := ⌊2 ^ n * x⌋₊
    set r := ⌊2 * (2 ^ n * x)⌋₊ % 2
    have hc : (⌊2 * (2 ^ n * x)⌋₊ : ℝ) = 2 * (m : ℝ) + (r : ℝ) := by
      rw [hf]; push_cast; ring
    rw [hc, div_pow, one_pow]
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    field_simp
    ring

theorem floor_div_pow_le {x : ℝ} (h0 : 0 ≤ x) (n : ℕ) : (⌊2 ^ n * x⌋₊ : ℝ) / 2 ^ n ≤ x := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2, mul_comm x]
  exact Nat.floor_le (by positivity)

theorem lt_floor_div_pow {x : ℝ} (n : ℕ) : x - (1 / 2 : ℝ) ^ n < (⌊2 ^ n * x⌋₊ : ℝ) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h := Nat.lt_floor_add_one (2 ^ n * x)
  rw [lt_div_iff₀ h2, sub_mul, one_div_pow, one_div, inv_mul_cancel₀ h2.ne', mul_comm x]
  linarith

/-- **The digits of `x ∈ [0,1)` sum to `x`.** -/
theorem hasSum_digitOf {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun j => bit (digitOf x j) * (1 / 2 : ℝ) ^ (j + 1)) x := by
  have hx : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr h1
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (bit_nonneg _)
    (pow_nonneg (by norm_num) _)) x).mpr ?_
  have hs : ∀ n, ∑ j ∈ Finset.range n, bit (digitOf x j) * (1 / 2 : ℝ) ^ (j + 1) =
      (⌊2 ^ n * x⌋₊ : ℝ) / 2 ^ n := fun n => by
    rw [sum_range_digitOf h0 n, hx, Nat.cast_zero, sub_zero]
  simp only [hs]
  have hl : Tendsto (fun n : ℕ => x - (1 / 2 : ℝ) ^ n) atTop (𝓝 x) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_sub x
    rwa [sub_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (lt_floor_div_pow n).le) (fun n => floor_div_pow_le h0 n)

theorem tsum_digitOf {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' j, bit (digitOf x j) * (1 / 2 : ℝ) ^ (j + 1) = x :=
  (hasSum_digitOf h0 h1).tsum_eq

/-- **A reading with the digits of `x ∈ [0,1)` has value `x`.** -/
theorem reading_val_eq {I : Type} (R : Reading I) (g : Path I) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) (h : ∀ j, R.digit j g = digitOf x j) : R.val g = x := by
  unfold Reading.val
  simp only [h]
  exact tsum_digitOf h0 h1

/-! ## The digits from a cut oracle -/

/-- `q / 2^e ≤ x` for the real `x` of the cut oracle `O i`: every dyadic number below
`q / 2^e` is in the cut. -/
def CutLeC (i : ℕ) (O : Oracle) (q e : ℕ) : Prop :=
  ∀ a b n : ℕ, dltC a b n q 0 e → Nat.pair a (Nat.pair b n) ∈ O i

theorem cutLeC_iff {i : ℕ} {O : Oracle} {x : ℝ} (hO : IsCutCode (O i) x) (q e : ℕ) :
    CutLeC i O q e ↔ (q : ℝ) ≤ 2 ^ e * x := by
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hq : dyv q 0 e = (q : ℝ) / 2 ^ e := by simp [dyv]
  have key : CutLeC i O q e ↔ dyv q 0 e ≤ x := by
    unfold CutLeC
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨a, b, n, h1, h2⟩ := exists_dyv_btwn hlt
      have hm := h a b n ((dltC_iff a b n q 0 e).mpr h2)
      rw [hO] at hm
      exact lt_asymm h1 hm
    · intro h a b n hd
      rw [hO]
      exact lt_of_lt_of_le ((dltC_iff a b n q 0 e).mp hd) h
  rw [key, hq, div_le_iff₀ h2, mul_comm x]

/-- The digit `j` of the real of the cut oracle `O i` is `1`: `⌊2^{j+1} x⌋₊` is some odd `m`. -/
def BinOneC (i : ℕ) (O : Oracle) (j : ℕ) : Prop :=
  ∃ m : ℕ, m % 2 = 1 ∧ CutLeC i O m (j + 1) ∧ ¬ CutLeC i O (m + 1) (j + 1)

/-- The graph of the digit function: `(j, b)` with `b = 1` if the digit `j` is `1` and `b = 0`
otherwise. -/
def BinDigitC (i : ℕ) (O : Oracle) (p : ℕ × ℕ) : Prop :=
  (p.2 = 1 ∧ BinOneC i O p.1) ∨ (p.2 = 0 ∧ ¬ BinOneC i O p.1)

theorem binOneC_iff {i : ℕ} {O : Oracle} {x : ℝ} (hO : IsCutCode (O i) x) (h0 : 0 ≤ x)
    (j : ℕ) : BinOneC i O j ↔ digitOf x j = true := by
  have hy : (0 : ℝ) ≤ 2 ^ (j + 1) * x := by positivity
  unfold BinOneC digitOf
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨m, hm, hle, hlt⟩
    rw [cutLeC_iff hO] at hle hlt
    push Not at hlt
    have hfl : ⌊2 ^ (j + 1) * x⌋₊ = m :=
      (Nat.floor_eq_iff hy).mpr ⟨hle, by exact_mod_cast hlt⟩
    rw [hfl]
    exact hm
  · intro h
    refine ⟨_, h, ?_, ?_⟩
    · rw [cutLeC_iff hO]
      exact Nat.floor_le hy
    · rw [cutLeC_iff hO, not_le]
      exact_mod_cast Nat.lt_floor_add_one _

/-- `BinOneC i O` reads only the oracle `O i`. -/
theorem binOneC_congr {i : ℕ} {O O' : Oracle} (h : O i = O' i) (j : ℕ) :
    BinOneC i O j ↔ BinOneC i O' j := by
  unfold BinOneC CutLeC
  rw [h]

theorem binDigitC_iff {i : ℕ} {O : Oracle} {x : ℝ} (hO : IsCutCode (O i) x) (h0 : 0 ≤ x)
    (j b : ℕ) : BinDigitC i O (j, b) ↔
      (b = 1 ∧ digitOf x j = true) ∨ (b = 0 ∧ digitOf x j = false) := by
  unfold BinDigitC
  simp only [binOneC_iff hO h0, Bool.not_eq_true]

/-- For every oracle, `BinDigitC` relates each `j` to some `b ∈ {0, 1}`. -/
theorem binDigitC_total (i : ℕ) (O : Oracle) (j : ℕ) : ∃ b < 2, BinDigitC i O (j, b) := by
  by_cases h : BinOneC i O j
  · exact ⟨1, by norm_num, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨0, by norm_num, Or.inr ⟨rfl, h⟩⟩

/-- For every oracle, `BinDigitC` relates each `j` to at most one `b`. -/
theorem binDigitC_unique {i : ℕ} {O : Oracle} {j b b' : ℕ} (h : BinDigitC i O (j, b))
    (h' : BinDigitC i O (j, b')) : b = b' := by
  unfold BinDigitC at h h'
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · rfl
  · exact absurd h h'
  · exact absurd h' h
  · rfl

/-! ## Arithmetical definitions -/

theorem arith_cutLeC (i : ℕ) : ArithOn fun O (p : ℕ × ℕ) => CutLeC i O p.1 p.2 := by
  have hd : PrimrecPred fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      dltC p.2.1 p.2.2.1 p.2.2.2 p.1.1 0 p.1.2 :=
    primrecPred_dltC.comp (Primrec.pair Primrec.snd (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.const 0) (Primrec.snd.comp Primrec.fst))))
  have hm : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      Nat.pair p.2.1 (Nat.pair p.2.2.1 p.2.2.2) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h : ArithOn fun O (p : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      dltC p.2.1 p.2.2.1 p.2.2.2 p.1.1 0 p.1.2 → Nat.pair p.2.1 (Nat.pair p.2.2.1 p.2.2.2) ∈ O i :=
    (ArithOn.prim hd).imp (ArithOn.mem i hm)
  refine (ArithOn.all (P := fun O (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ) =>
    dltC t.1 t.2.1 t.2.2 p.1 0 p.2 → Nat.pair t.1 (Nat.pair t.2.1 t.2.2) ∈ O i) h).of_iff
    fun O p => ?_
  unfold CutLeC
  constructor
  · intro h a b n
    exact h (a, b, n)
  · rintro h ⟨a, b, n⟩
    exact h a b n

theorem arith_binOneC (i : ℕ) : ArithOn fun O (j : ℕ) => BinOneC i O j := by
  have hle := arith_cutLeC i
  have h1 : ArithOn fun O (p : ℕ × ℕ) => CutLeC i O p.2 (p.1 + 1) :=
    hle.comp (Primrec.pair Primrec.snd (Primrec.succ.comp Primrec.fst))
  have h2 : ArithOn fun O (p : ℕ × ℕ) => CutLeC i O (p.2 + 1) (p.1 + 1) :=
    hle.comp (Primrec.pair (Primrec.succ.comp Primrec.snd) (Primrec.succ.comp Primrec.fst))
  have hodd : ArithOn fun (_ : Oracle) (p : ℕ × ℕ) => p.2 % 2 = 1 :=
    ArithOn.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1)
  exact (ArithOn.ex (P := fun O (j m : ℕ) =>
    m % 2 = 1 ∧ CutLeC i O m (j + 1) ∧ ¬ CutLeC i O (m + 1) (j + 1))
    (hodd.and (h1.and h2.not))).of_iff fun _ _ => Iff.rfl

/-- **The digit graph is arithmetical in the cut oracle**, uniformly. -/
theorem arith_binDigitC (i : ℕ) : ArithOn fun O (p : ℕ × ℕ) => BinDigitC i O p := by
  have h := (arith_binOneC i).comp (Primrec.fst (α := ℕ) (β := ℕ))
  exact (((ArithOn.eq Primrec.snd (Primrec.const 1)).and h).or
    ((ArithOn.eq Primrec.snd (Primrec.const 0)).and h.not)).of_iff fun _ _ => Iff.rfl

/-- The digit `j` is `1`, as an arithmetical relation on numbers (for `arith_pure`). -/
theorem arith_binOneC' (i : ℕ) : Arith fun O (j : ℕ) => BinOneC i O j :=
  (arith_binOneC i).toArith

end

end E1154.CTM
