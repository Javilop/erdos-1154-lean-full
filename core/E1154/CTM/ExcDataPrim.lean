import Mathlib
import E1154.CTM.CodedExc

/-!
# Primitive recursive numeric data for a setup with rational constants (WP3 for WP5)

`exists_excData`: if `C`, `t` and `d` are rational, the numeric data of a setup are given by an
`ExcData` whose functions are primitive recursive (`ExcData.Prim`, `ExcData.Agrees`,
`CodedExc.lean`). The constants `q`, `eps` and `b' - b` are then rational, so we can write:
- `bs j = ⌊q^j⌋₊ = a^j / b^j`;
- `prec j = ⌈q·bs j⌉₊ + 3`;
- `dm m = ⌊2^((b'-b)m)⌋₊`, the greatest `k` with `k^s ≤ 2^(pm)`;
- `thr j`, the least `k` with `2^(-(eps·bs j))/2 ≤ k/2^(prec j)`;
- `sq m = ⌈C·2^m⌉ + 1`.
Each of these is a bounded search `lsearch` (iteration of `g ↦ if Q g then g else g+1`), which is
primitive recursive by Mathlib's `Primrec.nat_iterate`.

## Search record (26 Dec 2026)

Mathlib (`fc4f59e`, `d747d52`): `Primrec.nat_iterate`, `Primrec.nat_div`, `Nat.Primrec.pow`,
`Nat.floor_div_eq_div` are reused. Mathlib has no primitive recursive `Nat.find` or `Nat.ceil`
of a rational power, so the bounded search `lsearch` is defined here. topology-by-example@`bc1c08a`
has nothing on primitive recursive real constants. `gh search code --language lean
"Primrec" "Nat.ceil"` gave no reusable match.
-/

open Real

namespace E1154.CTM

open E1154 Erdos1154

/-! ## Bounded search -/

/-- The least `k ≤ B` with `Q k` (or `B`), by iterating `g ↦ if Q g then g else g + 1`. -/
def lsearch (Q : ℕ → Prop) [DecidablePred Q] (B : ℕ) : ℕ :=
  (fun g => if Q g then g else g + 1)^[B] 0

theorem lsearch_inv (Q : ℕ → Prop) [DecidablePred Q] (n : ℕ) :
    (∀ k < lsearch Q n, ¬ Q k) ∧ (lsearch Q n = n ∨ Q (lsearch Q n)) := by
  induction n with
  | zero => simp [lsearch]
  | succ n ih =>
    have e : lsearch Q (n + 1) = if Q (lsearch Q n) then lsearch Q n else lsearch Q n + 1 :=
      Function.iterate_succ_apply' _ _ _
    obtain ⟨h1, h2⟩ := ih
    rw [e]
    by_cases hq : Q (lsearch Q n)
    · rw [show (if Q (lsearch Q n) then lsearch Q n else lsearch Q n + 1) = lsearch Q n by
        simp [hq]]
      exact ⟨h1, Or.inr hq⟩
    · rw [show (if Q (lsearch Q n) then lsearch Q n else lsearch Q n + 1) = lsearch Q n + 1 by
        simp [hq]]
      refine ⟨fun k hk => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact h1 k hk
        · exact hq
      · rcases h2 with h2 | h2
        · exact Or.inl (by omega)
        · exact absurd h2 hq

/-- For an upward closed `Q` that holds at `B`, `lsearch Q B` is the least `k` with `Q k`. -/
theorem lsearch_le_iff (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ a b, a ≤ b → Q a → Q b)
    (B : ℕ) (hB : Q B) (k : ℕ) : lsearch Q B ≤ k ↔ Q k := by
  obtain ⟨h1, h2⟩ := lsearch_inv Q B
  have hl : Q (lsearch Q B) := by
    rcases h2 with h2 | h2
    · rw [h2]; exact hB
    · exact h2
  constructor
  · intro hk
    exact hQ _ _ hk hl
  · intro hk
    by_contra h
    exact h1 k (by omega) hk

theorem primrec_lsearch {α : Type*} [Primcodable α] {Q : α → ℕ → Prop}
    [∀ a, DecidablePred (Q a)] (hQ : PrimrecPred fun p : α × ℕ => Q p.1 p.2) {B : α → ℕ}
    (hB : Primrec B) : Primrec fun a => lsearch (Q a) (B a) := by
  unfold lsearch
  refine Primrec.nat_iterate hB (Primrec.const 0) ?_
  exact Primrec.ite hQ Primrec.snd (Primrec.succ.comp Primrec.snd)

/-- Two natural numbers with the same upper bounds are equal. -/
theorem eq_of_le_iff {x y : ℕ} (h : ∀ k, x ≤ k ↔ y ≤ k) : x = y :=
  le_antisymm ((h y).mpr le_rfl) ((h x).mp le_rfl)

theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-! ## Ceilings and floors -/

/-- `⌈x / b⌉₊` on natural numbers. -/
def ceilDiv (x b : ℕ) : ℕ := lsearch (fun k => x ≤ b * k) x

theorem ceilDiv_eq (x b : ℕ) (hb : 0 < b) : ceilDiv x b = ⌈(x : ℝ) / b⌉₊ := by
  refine eq_of_le_iff fun k => ?_
  rw [ceilDiv, lsearch_le_iff _ (fun a c h ha => le_trans ha (Nat.mul_le_mul_left b h)) x
    (Nat.le_mul_of_pos_left x hb), Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hb)]
  constructor
  · intro h
    have : ((x : ℕ) : ℝ) ≤ ((b * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  · intro h
    have : ((x : ℕ) : ℝ) ≤ ((b * k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem primrec_ceilDiv : Primrec₂ ceilDiv := by
  have h := primrec_lsearch (α := ℕ × ℕ) (Q := fun p k => p.1 ≤ p.2 * k)
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) Primrec.fst
  exact h

/-- `⌊2^(p/s)⌋₊`-type floors: the greatest `k` with `k^s ≤ X`, as the least `k` with
`X < (k+1)^s`. -/
def floorRoot (s X : ℕ) : ℕ := lsearch (fun k => X < (k + 1) ^ s) X

theorem floorRoot_le_iff (s X : ℕ) (hs : 0 < s) (k : ℕ) :
    floorRoot s X ≤ k ↔ X < (k + 1) ^ s := by
  refine lsearch_le_iff _ (fun a c h ha => lt_of_lt_of_le ha
    (Nat.pow_le_pow_left (by omega) s)) X ?_ k
  calc X < X + 1 := Nat.lt_succ_self X
    _ ≤ (X + 1) ^ s := by
      calc X + 1 = (X + 1) ^ 1 := (pow_one _).symm
        _ ≤ (X + 1) ^ s := Nat.pow_le_pow_right (by omega) hs

theorem primrec_floorRoot : Primrec₂ floorRoot := by
  have h := primrec_lsearch (α := ℕ × ℕ) (Q := fun p k => p.2 < (k + 1) ^ p.1)
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
      (primrec_pow.comp (Primrec.succ.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)))
    Primrec.snd
  exact h

/-- `⌊2^((p/s) m)⌋₊ = floorRoot s (2^(p m))`. -/
theorem floor_two_rpow (p s m : ℕ) (hs : 0 < s) :
    ⌊(2 : ℝ) ^ ((p : ℝ) / s * m)⌋₊ = floorRoot s (2 ^ (p * m)) := by
  refine eq_of_le_iff fun k => ?_
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / s * m) := by positivity
  rw [floorRoot_le_iff s _ hs, ← Nat.lt_succ_iff, Nat.floor_lt hpos]
  have key : ((2 : ℝ) ^ ((p : ℝ) / s * m)) ^ s = (2 : ℝ) ^ (p * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (p : ℝ) / s * m * s = ((p * m : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [this, Real.rpow_natCast]
  constructor
  · intro h
    have h' := pow_lt_pow_left₀ h hpos (by omega : s ≠ 0)
    rw [key] at h'
    exact_mod_cast h'
  · intro h
    have h' : ((2 : ℝ) ^ ((p : ℝ) / s * m)) ^ s < ((k.succ : ℕ) : ℝ) ^ s := by
      rw [key]
      exact_mod_cast h
    exact lt_of_pow_lt_pow_left₀ s (by positivity) h'

/-! ## The threshold -/

/-- The threshold condition, cleared of denominators: for `eps = p/s`, `n = bs j`, `P = prec j`,
`2^(-(eps n))/2 ≤ k/2^P` iff `2^(P s) ≤ (2k)^s · 2^(p n)`. -/
theorem thr_cond_iff (p s n P k : ℕ) (hs : 0 < s) :
    (2 : ℝ) ^ (-((p : ℝ) / s * n)) / 2 ≤ (k : ℝ) / 2 ^ P ↔
      2 ^ (P * s) ≤ (2 * k) ^ s * 2 ^ (p * n) := by
  set x : ℝ := (p : ℝ) / s * n with hx
  have h2x : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
  have hneg : (2 : ℝ) ^ (-x) = ((2 : ℝ) ^ x)⁻¹ := Real.rpow_neg (by norm_num) x
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have e1 : (2 : ℝ) ^ (-x) / 2 ≤ (k : ℝ) / 2 ^ P ↔ (2 : ℝ) ^ P ≤ 2 * k * (2 : ℝ) ^ x := by
    rw [hneg, div_le_div_iff₀ (by norm_num) hP, inv_mul_le_iff₀ h2x]
    constructor <;> intro h <;> linarith
  rw [e1]
  have key : ((2 : ℝ) ^ x) ^ s = (2 : ℝ) ^ (p * n) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (p : ℝ) / s * n * s = ((p * n : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [this, Real.rpow_natCast]
  have hl : (0 : ℝ) ≤ 2 ^ P := hP.le
  have hr : (0 : ℝ) ≤ 2 * k * (2 : ℝ) ^ x := by positivity
  have hc1 : ((2 ^ (P * s) : ℕ) : ℝ) = ((2 : ℝ) ^ P) ^ s := by
    push_cast
    rw [pow_mul]
  have hc2 : (((2 * k) ^ s * 2 ^ (p * n) : ℕ) : ℝ) = (2 * k * (2 : ℝ) ^ x) ^ s := by
    rw [mul_pow (2 * (k : ℝ)) ((2 : ℝ) ^ x) s, key]
    push_cast
    ring
  rw [← Nat.cast_le (α := ℝ), hc1, hc2, pow_le_pow_iff_left₀ hl hr (by omega)]

/-- The least `k` with `2^(P s) ≤ (2k)^s · 2^(p n)`. -/
def thrN (p s n P : ℕ) : ℕ := lsearch (fun k => 2 ^ (P * s) ≤ (2 * k) ^ s * 2 ^ (p * n)) (2 ^ P)

theorem thrN_le_iff (p s n P k : ℕ) :
    thrN p s n P ≤ k ↔ 2 ^ (P * s) ≤ (2 * k) ^ s * 2 ^ (p * n) := by
  refine lsearch_le_iff _ (fun a c h ha => le_trans ha (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by omega) s))) _ ?_ k
  calc 2 ^ (P * s) = (2 ^ P) ^ s := by rw [pow_mul]
    _ ≤ (2 * 2 ^ P) ^ s := Nat.pow_le_pow_left (by omega) s
    _ ≤ (2 * 2 ^ P) ^ s * 2 ^ (p * n) := Nat.le_mul_of_pos_right _ (by positivity)

theorem primrec_thrN {α : Type*} [Primcodable α] {p s : ℕ} {n P : α → ℕ} (hn : Primrec n)
    (hP : Primrec P) : Primrec fun a => thrN p s (n a) (P a) := by
  unfold thrN
  refine primrec_lsearch (Q := fun a k => 2 ^ (P a * s) ≤ (2 * k) ^ s * 2 ^ (p * n a)) ?_
    (primrec_pow.comp (Primrec.const 2) hP)
  refine Primrec.nat_le.comp ?_ ?_
  · exact primrec_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (hP.comp Primrec.fst) (Primrec.const s))
  · exact Primrec.nat_mul.comp
      (primrec_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const s))
      (primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const p) (hn.comp Primrec.fst)))

/-! ## Rational constants -/

theorem exists_nat_div {r : ℚ} (hr : 0 < r) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (r : ℝ) = a / b := by
  refine ⟨r.num.toNat, r.den, by have := Rat.num_pos.mpr hr; omega, r.den_pos, ?_⟩
  have h0 : (0 : ℤ) ≤ r.num := (Rat.num_pos.mpr hr).le
  rw [Rat.cast_def]
  congr 1
  have : ((r.num.toNat : ℤ) : ℝ) = (r.num : ℝ) := by rw [Int.toNat_of_nonneg h0]
  exact_mod_cast this.symm

/-! ## The data -/

variable {I : Type} [LinearOrder I]

/-- **Primitive recursive numeric data** for a setup with rational `C`, `t` and `d`. -/
theorem exists_excData (P : Setup I) (hC : ∃ q : ℚ, P.C = q) (ht : ∃ q : ℚ, P.t = q)
    (hd : ∃ q : ℚ, P.d = q) : ∃ E : ExcData, E.Prim ∧ E.Agrees P := by
  obtain ⟨Cq, hCq⟩ := hC
  obtain ⟨tq, htq⟩ := ht
  obtain ⟨dq, hdq⟩ := hd
  have htpos : (0 : ℚ) < tq := by exact_mod_cast htq ▸ P.ht
  have hδ : (0 : ℚ) < dq - 2 * tq := by
    have := P.hd
    rw [htq, hdq] at this
    have : ((2 * tq : ℚ) : ℝ) < (dq : ℝ) := by push_cast; exact this
    have := (Rat.cast_lt (K := ℝ)).mp this
    linarith
  -- `q = a / b`
  obtain ⟨a, b, ha, hb, hq⟩ := exists_nat_div (r := 1 + (dq - 2 * tq) / (16 * tq))
    (by positivity)
  have hPq : P.q = (a : ℝ) / b := by
    rw [← hq, Setup.q, Setup.δ, htq, hdq]
    push_cast
    ring
  -- `eps = pe / se`
  obtain ⟨pe, se, -, hse, he⟩ := exists_nat_div (r := (dq - 2 * tq) / 32) (by positivity)
  have hPe : P.eps = (pe : ℝ) / se := by
    rw [← he, Setup.eps, Setup.δ, htq, hdq]
    push_cast
    ring
  -- `b' - b = pm / sm`
  obtain ⟨pm, sm, -, hsm, hm⟩ := exists_nat_div (r := (dq - 2 * tq) / 8) (by positivity)
  have hPm : P.b' - P.b = (pm : ℝ) / sm := by
    rw [← hm, Setup.b'_sub_b, Setup.δ, htq, hdq]
    push_cast
    ring
  -- `C = Cn / Cd`
  obtain ⟨Cn, Cd, -, hCd, hCnd⟩ := exists_nat_div (r := Cq) (by exact_mod_cast hCq ▸ P.hC)
  have hPC : P.C = (Cn : ℝ) / Cd := by rw [hCq, hCnd]
  -- the functions
  let bsF : ℕ → ℕ := fun j => a ^ j / b ^ j
  let precF : ℕ → ℕ := fun j => ceilDiv (a * bsF j) b + 3
  have hbs : ∀ j, bsF j = P.bs j := fun j => by
    simp only [bsF, Setup.bs, bucketStart, hPq, div_pow]
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    push_cast
    rfl
  have hprec : ∀ j, precF j = P.prec j := fun j => by
    simp only [precF, Setup.prec, ← hbs j, hPq, ceilDiv_eq _ _ hb]
    congr 2
    push_cast
    ring
  have pbs : Primrec bsF := Primrec.nat_div.comp (primrec_pow.comp (Primrec.const a) Primrec.id)
    (primrec_pow.comp (Primrec.const b) Primrec.id)
  have pprec : Primrec precF := Primrec.nat_add.comp (primrec_ceilDiv.comp
    (Primrec.nat_mul.comp (Primrec.const a) pbs) (Primrec.const b)) (Primrec.const 3)
  let E : ExcData :=
    { bs := bsF
      prec := precF
      Cn := Cn
      Cd := Cd
      Ac := P.Ac
      s0 := P.s0
      K := P.K
      thr := fun j => thrN pe se (bsF j) (precF j)
      dm := fun m => floorRoot sm (2 ^ (pm * m))
      sq := fun m => ceilDiv (Cn * 2 ^ m) Cd + 1 }
  refine ⟨E, ?_, ?_⟩
  · refine ⟨⟨pbs, pprec⟩, primrec_thrN pbs pprec, ?_, ?_⟩
    · exact primrec_floorRoot.comp (Primrec.const sm)
        (primrec_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const pm) Primrec.id))
    · exact Primrec.nat_add.comp (primrec_ceilDiv.comp (Primrec.nat_mul.comp (Primrec.const Cn)
        (primrec_pow.comp (Primrec.const 2) Primrec.id)) (Primrec.const Cd)) (Primrec.const 1)
  · refine ⟨⟨hbs, hprec, hCd, hPC.symm, rfl, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro j k
      show _ ↔ thrN pe se (bsF j) (precF j) ≤ k
      rw [thrN_le_iff, hPe, hbs, hprec, ← thr_cond_iff _ _ _ _ _ hse]
    · intro m
      show floorRoot sm (2 ^ (pm * m)) = _
      rw [Setup.dm, hPm, floor_two_rpow _ _ _ hsm]
    · intro m
      show ((ceilDiv (Cn * 2 ^ m) Cd + 1 : ℕ) : ℤ) = _
      rw [ceilDiv_eq _ _ hCd, hPC]
      have h0 : (0 : ℝ) ≤ ((Cn * 2 ^ m : ℕ) : ℝ) / Cd := by positivity
      rw [Nat.cast_add, Int.natCast_ceil_eq_ceil h0, Nat.cast_one]
      congr 2
      push_cast
      ring

end E1154.CTM
