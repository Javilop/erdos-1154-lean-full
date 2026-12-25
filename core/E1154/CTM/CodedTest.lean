import E1154.CTM.CutArith
import E1154.CTM.RowCode
import E1154.Marking

/-!
# The hit test on codes (WP5)

The terminal test of the game of a group is the hit test (2) of the paper: some bucket `j` of the
group has `n` in the bucket and a cell of the line code at level `n` within `(C + 1) 2^{-m}` of
`y₁ x̃ + y₂`, where `x̃` is the truncation of the input. On codes:

* the digits of the input are read in the row code of the reading (oracle `1`) at the coded piece;
* the parameter `y` is given by the cut oracles of its coordinates (oracles `2` and `3`);
* the line code `c` is given by its graph (oracle `4`), the set of `⟪n, ⟪a, b⟫⟫` with
  `a - b ∈ c n` (WP1's `lineGraph`, read through the numbers of `ℕ × ℕ × ℕ`).

`hitC` is arithmetical in the oracles (`arith_hitC`), and agrees with `HitTest` when the oracles
are the codes of the data (`hitC_iff`). The numeric data (bucket starts, precisions, `C`) are
given by `HitData`; for rational parameters they are primitive recursive.

Search record: see `CutArith.lean` and `RowCode.lean`; the test itself is core `Tables.lean`
(`HitTest`) and `Tests.lean` (`term`).
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## Words -/

/-- The binary number with the given digits, the first one most significant. -/
def wsum (l : List Bool) : ℕ := l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

theorem primrec_wsum : Primrec wsum := by
  have hh : Primrec₂ fun (_ : List Bool) (p : ℕ × Bool) => 2 * p.1 + if p.2 then 1 else 0 := by
    refine Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.snd)) ?_
    exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  exact (Primrec.list_foldl Primrec.id (Primrec.const 0) hh).of_eq fun l => rfl

theorem wsum_digits {I : Type} [LinearOrder I] (R : Reading I) (x : Path I) (p : ℕ) :
    wsum ((List.range p).map fun k => R.digit k x) = R.word p x := by
  induction p with
  | zero => simp [wsum, Reading.word]
  | succ p ih =>
    rw [Setup.word_succ, ← ih, List.range_succ, List.map_append, wsum, List.foldl_append]
    simp [wsum]

/-- The coded word: the digits read in the row code of the reading (oracle `1`). -/
def wordC (O : Oracle) (p : ℕ) (a : Asg) (w : ℕ) : Prop :=
  ∃ l : List Bool, l.length = p ∧
    (∀ k < p, ∃ b, l[k]? = some b ∧ olook (O 1) (encode (k, a)) = encode b) ∧ w = wsum l

theorem wordC_iff {I : Type} [LinearOrder I] (R : Reading I) (x : Path I) {O : Oracle} {p : ℕ} {a : Asg}
    (hd : ∀ k < p, olook (O 1) (encode (k, a)) = encode (R.digit k x)) (w : ℕ) :
    wordC O p a w ↔ w = R.word p x := by
  constructor
  · rintro ⟨l, hl, hk, rfl⟩
    have : l = (List.range p).map fun k => R.digit k x := by
      apply List.ext_getElem?
      intro k
      by_cases hkp : k < p
      · obtain ⟨b, hb, hb'⟩ := hk k hkp
        rw [hb, List.getElem?_map, List.getElem?_range hkp, Option.map_some]
        rw [hd k hkp] at hb'
        rw [encode_injective hb']
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rw [this, wsum_digits]
  · rintro rfl
    refine ⟨(List.range p).map fun k => R.digit k x, by simp, fun k hk => ⟨_, ?_, hd k hk⟩,
      (wsum_digits R x p).symm⟩
    rw [List.getElem?_map, List.getElem?_range hk, Option.map_some]

theorem arith_wordC : ArithOn fun O (q : ℕ × Asg × ℕ) => wordC O q.1 q.2.1 q.2.2 := by
  have h : ArithOn fun O (q : ℕ × Asg × ℕ) => ∃ l : List Bool, l.length = q.1 ∧
      (∀ k < q.1, ∃ b, l[k]? = some b ∧ olook (O 1) (encode (k, q.2.1)) = encode b) ∧
        q.2.2 = wsum l := by
    arith [arith_olook', primrec_wsum]
  exact h.of_iff fun _ _ => Iff.rfl

/-! ## The hit test -/

/-- Numeric data of the hit test: bucket starts, precisions, `C = Cn / Cd`, and the constants
`A`, `s₀` of the groups. -/
structure HitData where
  bs : ℕ → ℕ
  prec : ℕ → ℕ
  Cn : ℕ
  Cd : ℕ
  Ac : ℕ
  s0 : ℕ

/-- The numeric data are primitive recursive. -/
structure HitData.Prim (D : HitData) : Prop where
  bs : Primrec D.bs
  prec : Primrec D.prec

/-- The code `⟪a, ⟪b, n⟫⟫` of a dyadic number. -/
def dcode (d : ℕ × ℕ × ℕ) : ℕ := Nat.pair d.1 (Nat.pair d.2.1 d.2.2)

theorem primrec_dcode : Primrec dcode :=
  Primrec₂.natPair.comp Primrec.fst (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd))

/-- `cmpLe` on tuples. -/
def cmpLeT (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  cmpLe p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2

/-- `cmpGe` on tuples. -/
def cmpGeT (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  cmpGe p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2

/-- The dyadic number `d` is above the real with cut oracle `O i`. -/
def aboveC (O : Oracle) (i : ℕ) (d : ℕ × ℕ × ℕ) : Prop :=
  ∃ d' : ℕ × ℕ × ℕ, dltC d'.1 d'.2.1 d'.2.2 d.1 d.2.1 d.2.2 ∧ dcode d' ∉ O i

/-- The right end of the window, `(ia + 1) / 2^n + (C + 1) / 2^m`, as `(u₁ - u₂) / u₃`. -/
def wR (D : HitData) (j n ia ib : ℕ) : ℕ × ℕ × ℕ :=
  ((ia + 1) * D.Cd * 2 ^ D.bs j + (D.Cn + D.Cd) * 2 ^ n, ib * D.Cd * 2 ^ D.bs j,
    D.Cd * 2 ^ (n + D.bs j))

/-- The left end of the window, `(ia - ib) / 2^n - (C + 1) / 2^m`, as `(u₁ - u₂) / u₃`. -/
def wL (D : HitData) (j n ia ib : ℕ) : ℕ × ℕ × ℕ :=
  (ia * D.Cd * 2 ^ D.bs j, ib * D.Cd * 2 ^ D.bs j + (D.Cn + D.Cd) * 2 ^ n,
    D.Cd * 2 ^ (n + D.bs j))

/-- Upper bound of the test, through the cuts. -/
def upC (D : HitData) (O : Oracle) (j n ia ib w : ℕ) : Prop :=
  ∀ d : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ), dcode d.1 ∈ O 2 → dcode d.2 ∈ O 3 →
    cmpLeT (d.1, d.2, w, D.prec j, wR D j n ia ib)

/-- Lower bound of the test, through the cuts. -/
def lowC (D : HitData) (O : Oracle) (j n ia ib w : ℕ) : Prop :=
  ∀ d : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ), aboveC O 2 d.1 → aboveC O 3 d.2 →
    cmpGeT (d.1, d.2, w, D.prec j, wL D j n ia ib)

/-- The hit test at bucket `j`, on codes. -/
def hitC (D : HitData) (O : Oracle) (j : ℕ) (a : Asg) : Prop :=
  ∃ n, D.bs j ≤ n ∧ n < D.bs (j + 1) ∧ ∃ ia ib, Nat.pair n (Nat.pair ia ib) ∈ O 4 ∧
    ∃ w, wordC O (D.prec j) a w ∧ upC D O j n ia ib w ∧ lowC D O j n ia ib w

/-- The groups on codes: `j ∈ grp ℓ`. -/
def grpC (D : HitData) (ℓ j : ℕ) : Prop :=
  j < D.s0 * (D.Ac + Nk ℓ + 1) ∧ D.Ac * Nk ℓ ≤ D.bs j ∧ D.bs j < D.Ac * Nk (ℓ + 1)

/-- The terminal test of group `ℓ` on codes. -/
def termC (D : HitData) (O : Oracle) (ℓ : ℕ) (a : Asg) : Prop :=
  ∃ j, grpC D ℓ j ∧ hitC D O j a

theorem arith_aboveC (i : ℕ) : ArithOn fun O (d : ℕ × ℕ × ℕ) => aboveC O i d := by
  unfold aboveC
  have h : PrimrecPred fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      dltC p.2.1 p.2.2.1 p.2.2.2 p.1.1 p.1.2.1 p.1.2.2 :=
    primrecPred_dltC.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact ArithOn.ex (ArithOn.and (ArithOn.prim h)
    (ArithOn.not (ArithOn.mem i (primrec_dcode.comp Primrec.snd))))

section Arith

variable {D : HitData} (hD : D.Prim)
include hD

theorem primrec_wR : Primrec fun q : ℕ × ℕ × ℕ × ℕ => wR D q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hbs := hD.bs
  unfold wR
  arith [hbs, primrec_pow2']

theorem primrec_wL : Primrec fun q : ℕ × ℕ × ℕ × ℕ => wL D q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hbs := hD.bs
  unfold wL
  arith [hbs, primrec_pow2']

theorem arith_upC : ArithOn fun O (q : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    upC D O q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hpr := hD.prec
  have hR := primrec_wR hD
  unfold upC
  refine ArithOn.all (ArithOn.imp (ArithOn.mem 2 (primrec_dcode.comp (Primrec.fst.comp
    Primrec.snd))) (ArithOn.imp (ArithOn.mem 3 (primrec_dcode.comp (Primrec.snd.comp
    Primrec.snd))) (ArithOn.prim (primrecPred_cmpLe.comp ?_))))
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.snd.comp Primrec.snd)
    (Primrec.pair ?_ (Primrec.pair ?_ ?_)))
  · arith
  · arith [hpr]
  · exact hR.comp (Primrec.pair (by arith) (Primrec.pair (by arith) (Primrec.pair (by arith)
      (by arith))))

theorem arith_lowC : ArithOn fun O (q : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    lowC D O q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hpr := hD.prec
  have hL := primrec_wL hD
  unfold lowC
  refine ArithOn.all (ArithOn.imp ((arith_aboveC 2).comp (Primrec.fst.comp Primrec.snd))
    (ArithOn.imp ((arith_aboveC 3).comp (Primrec.snd.comp Primrec.snd))
      (ArithOn.prim (primrecPred_cmpGe.comp ?_))))
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.snd.comp Primrec.snd)
    (Primrec.pair ?_ (Primrec.pair ?_ ?_)))
  · arith
  · arith [hpr]
  · exact hL.comp (Primrec.pair (by arith) (Primrec.pair (by arith) (Primrec.pair (by arith)
      (by arith))))

theorem arith_hitC : ArithOn fun O (q : ℕ × Asg) => hitC D O q.1 q.2 := by
  have hbs := hD.bs
  have hpr := hD.prec
  have hup := arith_upC hD
  have hlow := arith_lowC hD
  have hw : ∀ {α : Type} [Primcodable α] {p : α → ℕ} {a : α → Asg} {w : α → ℕ}, Primrec p →
      Primrec a → Primrec w → ArithOn fun O x => wordC O (p x) (a x) (w x) :=
    fun hp ha hw => arith_wordC.comp (Primrec.pair hp (Primrec.pair ha hw))
  have hu : ∀ {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ f₅ : α → ℕ}, Primrec f₁ → Primrec f₂ →
      Primrec f₃ → Primrec f₄ → Primrec f₅ → ArithOn fun O x =>
        upC D O (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x) :=
    fun h1 h2 h3 h4 h5 => hup.comp (Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3
      (Primrec.pair h4 h5))))
  have hl : ∀ {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ f₅ : α → ℕ}, Primrec f₁ → Primrec f₂ →
      Primrec f₃ → Primrec f₄ → Primrec f₅ → ArithOn fun O x =>
        lowC D O (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x) :=
    fun h1 h2 h3 h4 h5 => hlow.comp (Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3
      (Primrec.pair h4 h5))))
  unfold hitC
  arith [hbs, hpr, hw, hu, hl]

theorem arith_termC : ArithOn fun O (q : ℕ × Asg) => termC D O q.1 q.2 := by
  have hbs := hD.bs
  have hhit := arith_hitC hD
  have hh : ∀ {α : Type} [Primcodable α] {j : α → ℕ} {a : α → Asg}, Primrec j → Primrec a →
      ArithOn fun O x => hitC D O (j x) (a x) :=
    fun hj ha => hhit.comp (Primrec.pair hj ha)
  unfold termC grpC
  arith [hbs, hh, primrec_Nk']

end Arith

/-! ## The hit test on codes agrees with `HitTest` -/

/-- A point within `r` of a closed dyadic interval. -/
theorem exists_cell1_iff {n : ℕ} {k : ℤ} {v r : ℝ} (hr : 0 ≤ r) :
    (∃ z ∈ cell1 n k, |v - z| ≤ r) ↔ (k : ℝ) / 2 ^ n - r ≤ v ∧ v ≤ ((k : ℝ) + 1) / 2 ^ n + r := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hab : (k : ℝ) / 2 ^ n ≤ ((k : ℝ) + 1) / 2 ^ n := by
    apply div_le_div_of_nonneg_right _ h2.le; linarith
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, hz⟩
    rw [abs_le] at hz
    constructor <;> linarith
  · rintro ⟨h1, h2'⟩
    refine ⟨max ((k : ℝ) / 2 ^ n) (min v (((k : ℝ) + 1) / 2 ^ n)),
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
    rw [abs_le]
    constructor
    · rcases le_total ((k : ℝ) / 2 ^ n) (min v (((k : ℝ) + 1) / 2 ^ n)) with h | h
      · rw [max_eq_right h]; have := min_le_left v (((k : ℝ) + 1) / 2 ^ n); linarith
      · rw [max_eq_left h]
        rcases le_total v (((k : ℝ) + 1) / 2 ^ n) with h' | h'
        · rw [min_eq_left h'] at h; linarith
        · rw [min_eq_right h'] at h; linarith
    · rcases le_total ((k : ℝ) / 2 ^ n) (min v (((k : ℝ) + 1) / 2 ^ n)) with h | h
      · rw [max_eq_right h]
        rcases le_total v (((k : ℝ) + 1) / 2 ^ n) with h' | h'
        · rw [min_eq_left h']; linarith
        · rw [min_eq_right h']; linarith
      · rw [max_eq_left h]
        rcases le_total v (((k : ℝ) + 1) / 2 ^ n) with h' | h'
        · rw [min_eq_left h'] at h; linarith
        · rw [min_eq_right h'] at h
          have : (k : ℝ) / 2 ^ n < ((k : ℝ) + 1) / 2 ^ n := by
            apply div_lt_div_of_pos_right _ h2; linarith
          linarith

theorem aboveC_iff {O : Oracle} {i : ℕ} {y : ℝ} (hS : IsCutCode (O i) y) (d : ℕ × ℕ × ℕ) :
    aboveC O i d ↔ y < dyv d.1 d.2.1 d.2.2 := by
  rw [lt_dyv_iff hS]
  unfold aboveC dcode
  simp only [dltC_iff, Prod.exists]

theorem wR_val (D : HitData) (hCd : 0 < D.Cd) (j n ia ib : ℕ) :
    (((wR D j n ia ib).1 : ℝ) - (wR D j n ia ib).2.1) / (wR D j n ia ib).2.2 =
      (((ia : ℤ) - ib : ℤ) + 1) / 2 ^ n + ((D.Cn : ℝ) / D.Cd + 1) / 2 ^ D.bs j := by
  have hc : (0 : ℝ) < D.Cd := by exact_mod_cast hCd
  unfold wR
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem wL_val (D : HitData) (hCd : 0 < D.Cd) (j n ia ib : ℕ) :
    (((wL D j n ia ib).1 : ℝ) - (wL D j n ia ib).2.1) / (wL D j n ia ib).2.2 =
      (((ia : ℤ) - ib : ℤ) : ℝ) / 2 ^ n - ((D.Cn : ℝ) / D.Cd + 1) / 2 ^ D.bs j := by
  have hc : (0 : ℝ) < D.Cd := by exact_mod_cast hCd
  unfold wL
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem upC_iff (D : HitData) (hCd : 0 < D.Cd) {O : Oracle} {y : ℝ × ℝ}
    (h₂ : IsCutCode (O 2) y.1) (h₃ : IsCutCode (O 3) y.2) (j n ia ib w : ℕ) :
    upC D O j n ia ib w ↔ y.1 * ((w : ℝ) / 2 ^ D.prec j) + y.2 ≤
      (((ia : ℤ) - ib : ℤ) + 1) / 2 ^ n + ((D.Cn : ℝ) / D.Cd + 1) / 2 ^ D.bs j := by
  have hu : 0 < (wR D j n ia ib).2.2 := by unfold wR; positivity
  rw [upper_iff h₂ h₃ (by positivity), ← wR_val D hCd]
  unfold upC cmpLeT dcode
  simp only [Prod.forall, cmpLe_iff _ _ _ _ _ _ _ _ _ _ _ hu]

theorem lowC_iff (D : HitData) (hCd : 0 < D.Cd) {O : Oracle} {y : ℝ × ℝ}
    (h₂ : IsCutCode (O 2) y.1) (h₃ : IsCutCode (O 3) y.2) (j n ia ib w : ℕ) :
    lowC D O j n ia ib w ↔ (((ia : ℤ) - ib : ℤ) : ℝ) / 2 ^ n - ((D.Cn : ℝ) / D.Cd + 1) / 2 ^ D.bs j ≤
      y.1 * ((w : ℝ) / 2 ^ D.prec j) + y.2 := by
  have hu : 0 < (wL D j n ia ib).2.2 := by unfold wL; positivity
  rw [lower_iff h₂ h₃ (by positivity), ← wL_val D hCd]
  unfold lowC cmpGeT
  simp only [Prod.forall, aboveC_iff h₂, aboveC_iff h₃, cmpGe_iff _ _ _ _ _ _ _ _ _ _ _ hu]

/-- **The hit test on codes.** When the oracles are the codes of the data and the piece decides
the digits read by the test, `hitC` is `HitTest`. -/
theorem hitC_iff {I : Type} [LinearOrder I] (ι : I ↪ ℕ) (R : Reading I) (q C : ℝ) (c : LineCode)
    (y : ℝ × ℝ) (x : Path I) (D : HitData) (hbs : ∀ j, D.bs j = bucketStart q j)
    (hprec : ∀ j, D.prec j = ⌈q * bucketStart q j⌉₊ + 3) (hCd : 0 < D.Cd)
    (hC : (D.Cn : ℝ) / D.Cd = C) {O : Oracle} (hO1 : O 1 = digitCode ι R)
    (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ c n)
    (deps : ℕ → Finset (Move I))
    (hdeps : ∀ k (x x' : Path I), (∀ ν ∈ deps k, x ν = x' ν) → R.digit k x = R.digit k x')
    {a : Asg} (ha : Cons ι a x) (j : ℕ)
    (hcov : ∀ k < D.prec j, ∀ ν ∈ deps k, Assigned ι a ν) :
    hitC D O j a ↔ HitTest R q C c y x j := by
  have hd : ∀ k < D.prec j, olook (O 1) (encode (k, a)) = encode (R.digit k x) := by
    intro k hk
    rw [hO1]
    exact olook_digitCode ι R ha (hdeps k) (hcov k hk)
  have hw := wordC_iff R x hd
  have hr : (0 : ℝ) ≤ (C + 1) / 2 ^ bucketStart q j := by
    rw [← hC]; have : (0 : ℝ) ≤ (D.Cn : ℝ) / D.Cd := by positivity
    positivity
  unfold hitC HitTest
  simp only [hbs]
  refine exists_congr fun n => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [hw, exists_eq_left, upC_iff D hCd hO2 hO3, lowC_iff D hCd hO2 hO3, hO4, hbs, hC]
  rw [← hprec j, Setup.trunc_eq_word]
  simp only [unionAt, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ia, ib, hk, h1, h2⟩
    obtain ⟨z, hz, hz'⟩ := (exists_cell1_iff hr).mpr ⟨h2, h1⟩
    exact ⟨z, ⟨_, hk, hz⟩, hz'⟩
  · rintro ⟨z, ⟨i, hi, hz⟩, hz'⟩
    obtain ⟨h2, h1⟩ := (exists_cell1_iff hr).mp ⟨z, hz, hz'⟩
    have e : ((i.toNat : ℤ) - ((-i).toNat : ℤ)) = i := Int.toNat_sub_toNat_neg i
    exact ⟨i.toNat, (-i).toNat, by rw [e]; exact hi, by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- The numeric data of a setup. -/
structure HitData.Agrees {I : Type} [LinearOrder I] (D : HitData) (P : Setup I) : Prop where
  bs : ∀ j, D.bs j = P.bs j
  prec : ∀ j, D.prec j = P.prec j
  Cd : 0 < D.Cd
  C : (D.Cn : ℝ) / D.Cd = P.C
  Ac : D.Ac = P.Ac
  s0 : D.s0 = P.s0

theorem grpC_iff {I : Type} [LinearOrder I] {P : Setup I} {D : HitData} (hD : D.Agrees P)
    (ℓ j : ℕ) : grpC D ℓ j ↔ j ∈ P.grp ℓ := by
  unfold grpC Setup.grp Setup.Jb
  simp only [Finset.mem_filter, Finset.mem_range, hD.bs, hD.Ac, hD.s0]

/-- **The terminal test on codes.** -/
theorem termC_iff {I : Type} [LinearOrder I] (ι : I ↪ ℕ) (P : Setup I) {D : HitData}
    (hD : D.Agrees P) (y : ℝ × ℝ) (x : Path I) {O : Oracle} (hO1 : O 1 = digitCode ι P.R)
    (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    {a : Asg} (ha : Cons ι a x) (ℓ : ℕ) (hcov : ∀ ν ∈ P.Sl ℓ, Assigned ι a ν) :
    termC D O ℓ a ↔ P.term ℓ y x := by
  unfold termC Setup.term
  refine exists_congr fun j => ?_
  rw [grpC_iff hD]
  refine and_congr_right fun hj => ?_
  refine hitC_iff ι P.R P.q P.C P.c y x D hD.bs (fun j => by rw [hD.prec]; rfl) hD.Cd hD.C hO1
    hO2 hO3 hO4 P.digitDeps (fun k x x' h => P.digitDeps_spec k x x' h) ha j ?_
  intro k hk ν hν
  apply hcov
  simp only [Setup.Sl, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inr ⟨j, hj, k, by rw [← hD.prec]; exact hk, hν⟩

end E1154.CTM
