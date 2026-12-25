import Mathlib
import E1154.Assembly
import E1154.Geometry

/-!
# The numerical facts, and Theorem 6

Tower estimates for `N_k`, `B_k`, `Q_k`, the caps and the loss exponents, the cost,
separation and precision conditions, the count of the exceptions, and the proof of
the table lemma (`tableLemma : TableLemma`).
-/

open Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

/-! ## Elementary tower inequalities -/

theorem lin_le_pow (Y : ℕ) (hY : 8 ≤ Y) : 8 * Y ≤ 2 ^ Y := by
  induction Y, hY using Nat.le_induction with
  | base => norm_num
  | succ Y hY ih =>
    have : 8 ≤ 2 ^ Y :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ Y by omega))
    rw [pow_succ]; omega

theorem sq_le_pow (X : ℕ) (hX : 4 ≤ X) : X * X ≤ 2 ^ X := by
  induction X, hX using Nat.le_induction with
  | base => norm_num
  | succ X hX ih =>
    rw [pow_succ]; nlinarith

/-- `2^{X/2+1} + X + 1 ≤ 2^{X-2}` for `X ≥ 16`. -/
theorem tower_a (X : ℕ) (hX : 16 ≤ X) : 2 ^ (X / 2 + 1) + X + 1 ≤ 2 ^ (X - 2) := by
  set Y := X / 2 with hYdef
  have hY : 8 ≤ Y := by omega
  have hXY : X ≤ 2 * Y + 1 := by omega
  have h1 := lin_le_pow Y hY
  have h3 : 64 ≤ 2 ^ (Y - 2) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 6 ≤ Y - 2 by omega))
  have h2 : 64 * 2 ^ Y ≤ 2 ^ (X - 2) := by
    calc 64 * 2 ^ Y ≤ 2 ^ (Y - 2) * 2 ^ Y := Nat.mul_le_mul_right _ h3
      _ = 2 ^ (Y - 2 + Y) := by rw [pow_add]
      _ ≤ 2 ^ (X - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0 : 1 ≤ 2 ^ Y := Nat.one_le_two_pow
  rw [pow_succ]
  omega

theorem two_pow_sub_two (X : ℕ) (hX : 2 ≤ X) : 4 * 2 ^ (X - 2) = 2 ^ X := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega

theorem two_pow_sub_one (X : ℕ) (hX : 1 ≤ X) : 2 * 2 ^ (X - 1) = 2 ^ X := by
  rw [← pow_succ']; congr 1; omega

theorem pow_add_one_le (a : ℕ) : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
  have := @Nat.one_le_two_pow a
  rw [pow_succ]; omega

theorem ex_ge16 (k : ℕ) : 16 ≤ ex k := by have := ex_ge k; omega

theorem ex_succ' (k : ℕ) : ex (k + 1) = 2 ^ ex k := rfl

/-- `x/4` and `x/2` of a power of two. -/
theorem pow_div4 (X : ℕ) (hX : 2 ≤ X) : 2 ^ X / 4 = 2 ^ (X - 2) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.pow_div hX (by norm_num)]

theorem pow_div2 (X : ℕ) (hX : 1 ≤ X) : 2 ^ X / 2 = 2 ^ (X - 1) := by
  simpa using (Nat.pow_div (x := 2) (m := X) (n := 1) hX (by norm_num))

theorem two_add_le (a : ℕ) (ha : 1 ≤ a) : 2 + 2 ^ a ≤ 2 ^ (a + 1) := by
  have h1 : 2 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
  have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  omega

/-- `ℓ q_k` is at least `k + 1`, so `2k ≤ Q_k`. -/
theorem two_le_Qk (k : ℕ) : 2 * k ≤ Qk k := by
  have hex := ex_ge k
  have h1 : k / 2 + 4 ≤ ex k / 4 := by omega
  have h2 : k / 2 + 1 ≤ 2 ^ (k / 2) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k / 2 + 4) ≤ lq k := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ (k / 2 + 4) = 16 * 2 ^ (k / 2) := by rw [pow_add]; ring
  have h5 : k + 1 ≤ lq k := by omega
  have h6 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h7 : 2 ^ (k + 1) ≤ Qk k := Nat.pow_le_pow_right (by norm_num) h5
  have h8 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h9 : k < 2 ^ k := Nat.lt_two_pow_self
  omega

namespace Setup

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Setup I)

/-! ## Caps -/

def c0 : ℕ := P.s0 * (P.Ac + 2) + P.K + 16

theorem Jb_pos (ℓ : ℕ) : 1 ≤ P.Jb ℓ := by
  unfold Jb
  have : 1 ≤ P.s0 := by unfold s0; omega
  nlinarith

theorem Hbar_pos (ℓ : ℕ) : 1 ≤ Hbar ℓ := by
  unfold Hbar; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem Jb_mono : Monotone P.Jb := by
  intro a b h
  unfold Jb
  exact Nat.mul_le_mul_left _ (by have := Nk_mono h; omega)

theorem Hbar_mono : Monotone Hbar := by
  intro a b h
  unfold Hbar
  calc (2 ^ Nk (a - 1) + 1) ^ (2 ^ Bk (a - 1) * (a * a))
      ≤ (2 ^ Nk (b - 1) + 1) ^ (2 ^ Bk (a - 1) * (a * a)) := by
        apply Nat.pow_le_pow_left
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nk_mono (show a - 1 ≤ b - 1 by omega))
        omega
    _ ≤ (2 ^ Nk (b - 1) + 1) ^ (2 ^ Bk (b - 1) * (b * b)) := by
        apply Nat.pow_le_pow_right (Nat.succ_pos _)
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_right (by norm_num) (Bk_mono (show a - 1 ≤ b - 1 by omega))
        · exact Nat.mul_le_mul h h

theorem cap_mono : Monotone P.cap := by
  intro a b h
  unfold cap
  gcongr
  · exact P.Jb_mono h
  · exact Hbar_mono h

theorem JbHbar_le_cap (ℓ : ℕ) : P.Jb ℓ * Hbar ℓ ≤ P.cap ℓ := by
  unfold cap
  have h1 := P.Jb_pos ℓ
  have h2 := Hbar_pos ℓ
  have h3 : 1 ≤ P.K - 1 := by have := P.K_ge_two; omega
  calc P.Jb ℓ * Hbar ℓ = (P.Jb ℓ * Hbar ℓ) * 1 * 1 * 1 := by ring
    _ ≤ (P.Jb ℓ * Hbar ℓ) * P.Jb ℓ ^ 2 * Hbar ℓ * (P.K - 1) := by
        gcongr
        · exact Nat.one_le_pow _ _ h1
    _ = P.Jb ℓ ^ 3 * Hbar ℓ ^ 2 * (P.K - 1) := by ring

theorem K_le_cap (ℓ : ℕ) : P.K ≤ P.cap ℓ + 1 := by
  unfold cap
  have h1 : 1 ≤ P.Jb ℓ ^ 3 := Nat.one_le_pow _ _ (P.Jb_pos ℓ)
  have h2 : 1 ≤ Hbar ℓ ^ 2 := Nat.one_le_pow _ _ (Hbar_pos ℓ)
  have h3 : P.K - 1 ≤ P.Jb ℓ ^ 3 * Hbar ℓ ^ 2 * (P.K - 1) := by
    calc P.K - 1 = 1 * 1 * (P.K - 1) := by ring
      _ ≤ _ := by gcongr
  omega

theorem Jb_bound (k : ℕ) (hk : P.c0 ≤ ex k) : P.Jb (k + 1) ≤ 2 ^ (2 ^ (ex k + 1)) := by
  set X := ex k
  have hN : Nk (k + 1) = 2 ^ (2 ^ X) := rfl
  have hN1 : 1 ≤ Nk (k + 1) := Nat.one_le_two_pow
  have h1 : P.Jb (k + 1) ≤ P.s0 * (P.Ac + 2) * Nk (k + 1) := by
    unfold Jb
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith
  have hX2 : X < 2 ^ X := Nat.lt_two_pow_self
  have h2 : P.s0 * (P.Ac + 2) ≤ 2 ^ X := by unfold c0 at hk; omega
  calc P.Jb (k + 1) ≤ P.s0 * (P.Ac + 2) * Nk (k + 1) := h1
    _ ≤ 2 ^ X * 2 ^ (2 ^ X) := by rw [hN]; exact Nat.mul_le_mul_right _ h2
    _ = 2 ^ (X + 2 ^ X) := by rw [pow_add]
    _ ≤ 2 ^ (2 ^ (X + 1)) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)

theorem Hbar_bound (k : ℕ) : Hbar (k + 1) ≤ 2 ^ (2 ^ (2 ^ (ex k / 2) + 2 * ex k + 1)) := by
  set X := ex k
  have hex := ex_ge k
  have hHb : Hbar (k + 1) = (2 ^ (2 ^ X) + 1) ^ (2 ^ (2 ^ (X / 2)) * ((k + 1) * (k + 1))) := by
    unfold Hbar; simp only [Nat.add_sub_cancel]; rfl
  have hk1 : (k + 1) * (k + 1) ≤ 2 ^ X :=
    le_trans (Nat.mul_le_mul (show k + 1 ≤ X by omega) (show k + 1 ≤ X by omega))
      (sq_le_pow X (by omega))
  rw [hHb]
  calc (2 ^ (2 ^ X) + 1) ^ (2 ^ (2 ^ (X / 2)) * ((k + 1) * (k + 1)))
      ≤ (2 ^ (2 ^ X + 1)) ^ (2 ^ (2 ^ (X / 2)) * 2 ^ X) := by
        apply le_trans (Nat.pow_le_pow_left (pow_add_one_le _) _)
        exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ hk1)
    _ = 2 ^ ((2 ^ X + 1) * 2 ^ (2 ^ (X / 2) + X)) := by rw [← pow_mul, pow_add]
    _ ≤ 2 ^ (2 ^ (X + 1) * 2 ^ (2 ^ (X / 2) + X)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.mul_le_mul_right
        have := pow_add_one_le X
        have h1 : 1 ≤ 2 ^ X := Nat.one_le_two_pow
        rw [pow_succ]; omega
    _ = 2 ^ (2 ^ (2 ^ (X / 2) + 2 * X + 1)) := by
        rw [← pow_add]; congr 2; ring

/-- `cap_{k+1} + 1 ≤ 2^{2^{2^{X/2+1}}}` with `X = ex k`. -/
theorem cap_bound (k : ℕ) (hk : P.c0 ≤ ex k) :
    P.cap (k + 1) + 1 ≤ 2 ^ (2 ^ (2 ^ (ex k / 2 + 1))) := by
  set X := ex k with hX
  have h16 : 16 ≤ X := by unfold c0 at hk; omega
  have hJ := P.Jb_bound k hk
  have hH := Hbar_bound k
  have hX2 : X < 2 ^ X := Nat.lt_two_pow_self
  have hK : P.K - 1 ≤ 2 ^ X := by unfold c0 at hk; omega
  set G := 2 ^ (X / 2) + 2 * X + 1 with hG
  have hcap : P.cap (k + 1) ≤ 2 ^ (3 * 2 ^ (X + 1) + 2 * 2 ^ G + X) := by
    unfold cap
    calc P.Jb (k + 1) ^ 3 * Hbar (k + 1) ^ 2 * (P.K - 1)
        ≤ (2 ^ (2 ^ (X + 1))) ^ 3 * (2 ^ (2 ^ G)) ^ 2 * 2 ^ X := by gcongr
      _ = 2 ^ (3 * 2 ^ (X + 1) + 2 * 2 ^ G + X) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  -- exponent bookkeeping
  have hY := lin_le_pow (X / 2) (by omega)
  have e1 : X + 3 ≤ G + 1 := by
    have : 1 ≤ 2 ^ (X / 2) := Nat.one_le_two_pow
    omega
  have e2 : 2 ^ (X + 3) ≤ 2 ^ (G + 1) := Nat.pow_le_pow_right (by norm_num) e1
  have e3 : 2 ^ (X + 3) = 4 * 2 ^ (X + 1) := by rw [pow_add, pow_add]; ring
  have e4 : 2 ^ (G + 1) = 2 * 2 ^ G := by rw [pow_succ]; ring
  have e5 : 2 ^ (G + 2) = 4 * 2 ^ G := by rw [pow_add]; ring
  have e6 : X + 1 ≤ 2 ^ (X + 1) := (Nat.lt_two_pow_self).le
  have hE : 3 * 2 ^ (X + 1) + 2 * 2 ^ G + X + 1 ≤ 2 ^ (G + 2) := by omega
  have hG2 : G + 2 ≤ 2 ^ (X / 2 + 1) := by rw [pow_succ]; omega
  calc P.cap (k + 1) + 1 ≤ 2 ^ (3 * 2 ^ (X + 1) + 2 * 2 ^ G + X) + 1 := by omega
    _ ≤ 2 ^ (3 * 2 ^ (X + 1) + 2 * 2 ^ G + X + 1) := pow_add_one_le _
    _ ≤ 2 ^ (2 ^ (G + 2)) := Nat.pow_le_pow_right (by norm_num) hE
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hG2)

theorem Pfull_bound (k : ℕ) (hk : P.c0 ≤ ex k) :
    P.Pfull (k + 2) ≤ 2 ^ (2 ^ (2 ^ (ex k / 2 + 1)) * (k + 2)) := by
  unfold Pfull
  calc ∏ j ∈ range (k + 2), (1 + P.cap j) ≤ (1 + P.cap (k + 1)) ^ (range (k + 2)).card := by
        apply Finset.prod_le_pow_card
        intro j hj
        have := P.cap_mono (show j ≤ k + 1 by have := mem_range.mp hj; omega)
        omega
    _ ≤ (2 ^ (2 ^ (2 ^ (ex k / 2 + 1)))) ^ (k + 2) := by
        rw [card_range]
        apply Nat.pow_le_pow_left
        have := P.cap_bound k hk
        omega
    _ = _ := by rw [← pow_mul]

/-- The key estimate: `4 lq P ≤ 2^{2^{X-1} - X}` with `X = ex (k+1)`. -/
theorem key4 (k : ℕ) (hk : P.c0 ≤ ex k) :
    4 * lq (k + 2) * P.Pfull (k + 2) ≤ 2 ^ (2 ^ (ex (k + 1) - 1) - ex (k + 1)) := by
  set Z := ex k with hZ
  have h16 : 16 ≤ Z := by unfold c0 at hk; omega
  have hex := ex_ge k
  set X := ex (k + 1) with hX
  have hXZ : X = 2 ^ Z := rfl
  have hX16 : 16 ≤ X := ex_ge16 _
  have hlq : lq (k + 2) = 2 ^ (2 ^ (X - 2)) := by
    unfold lq
    rw [show ex (k + 2) = 2 ^ X from rfl, pow_div4 X (by omega)]
  have hP := P.Pfull_bound k hk
  set g := 2 ^ (Z / 2 + 1)
  -- exponent arithmetic
  have ta := tower_a Z h16
  have hZh := @Nat.one_le_two_pow (Z / 2)
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hk2 : k + 2 ≤ 2 ^ Z := by omega
  have hprod : 2 ^ g * (k + 2) ≤ 2 ^ (Z + g) := by
    calc 2 ^ g * (k + 2) ≤ 2 ^ g * 2 ^ Z := Nat.mul_le_mul_left _ hk2
      _ = 2 ^ (Z + g) := by rw [← pow_add, add_comm]
  have hZg : Z + g + 1 ≤ X - 2 := by
    have := two_pow_sub_two Z (by omega)
    have : 1 ≤ 2 ^ (Z - 2) := Nat.one_le_two_pow
    omega
  have hsum : 2 + X + 2 ^ (Z + g) ≤ 2 ^ (X - 2) := by
    have h1 : 2 ^ (Z + g + 1) ≤ 2 ^ (X - 2) := Nat.pow_le_pow_right (by norm_num) hZg
    have h2 : 2 ^ (Z + g + 1) = 2 * 2 ^ (Z + g) := by rw [pow_succ]; ring
    have h3 : 2 ^ (Z + 1) ≤ 2 ^ (Z + g) :=
      Nat.pow_le_pow_right (by norm_num) (by have : 1 ≤ g := Nat.one_le_two_pow; omega)
    have h4 : 2 ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
    omega
  have hX1 := two_pow_sub_one X (by omega)
  have hX2' := two_pow_sub_two X (by omega)
  have hX12 : 2 ^ (X - 1) = 2 * 2 ^ (X - 2) := by omega
  have hexp : 2 + 2 ^ (X - 2) + 2 ^ g * (k + 2) ≤ 2 ^ (X - 1) - X := by omega
  calc 4 * lq (k + 2) * P.Pfull (k + 2)
      ≤ 2 ^ 2 * 2 ^ (2 ^ (X - 2)) * 2 ^ (2 ^ g * (k + 2)) := by
        rw [hlq, show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.mul_le_mul_left _ hP
    _ = 2 ^ (2 + 2 ^ (X - 2) + 2 ^ g * (k + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexp

theorem qcap_at (k : ℕ) (hk : P.c0 ≤ ex k) : 4 * (P.cap (k + 1) + 1) ≤ Qk (k + 1) := by
  set X := ex k
  have h16 : 16 ≤ X := by unfold c0 at hk; omega
  have hc := P.cap_bound k hk
  have hQ : Qk (k + 1) = 2 ^ (2 ^ (2 ^ (X - 2))) := by
    unfold Qk lq; rw [show ex (k + 1) = 2 ^ X from rfl, pow_div4 X (by omega)]
  have ta := tower_a X h16
  have hXh' := @Nat.one_le_two_pow (X / 2)
  have h1 : 2 ^ (X / 2 + 1) + 2 ≤ 2 ^ (X - 2) := by omega
  calc 4 * (P.cap (k + 1) + 1) ≤ 2 ^ 2 * 2 ^ (2 ^ (2 ^ (X / 2 + 1))) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.mul_le_mul_left _ hc
    _ = 2 ^ (2 + 2 ^ (2 ^ (X / 2 + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ (2 ^ (2 ^ (X / 2 + 1) + 1)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        exact two_add_le _ Nat.one_le_two_pow
    _ ≤ _ := by
        rw [hQ]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem room_at (k : ℕ) (hk : P.c0 ≤ ex k) :
    4 * P.Jb (k + 2) * Hbar (k + 2) * (Qk (k + 2) * Qk (k + 2)) ^ (P.Pfull (k + 2) - 1) <
      2 ^ (Bk (k + 2) / 2) := by
  have hk1 : P.c0 ≤ ex (k + 1) := le_trans hk (ex_mono (Nat.le_succ k))
  set X := ex (k + 1) with hX
  have h16 : 16 ≤ X := ex_ge16 _
  have hc : P.cap (k + 2) + 1 ≤ 2 ^ (2 ^ (2 ^ (X / 2 + 1))) := P.cap_bound (k + 1) hk1
  have hJH := P.JbHbar_le_cap (k + 2)
  have hXh := @Nat.one_le_two_pow (X / 2)
  have h4 := P.key4 k hk
  set A := 2 ^ (X - 1) - X
  set lqv := lq (k + 2)
  set Pv := P.Pfull (k + 2)
  have hBk : Bk (k + 2) / 2 = 2 ^ (2 ^ (X - 1) - 1) := by
    unfold Bk
    rw [show ex (k + 2) = 2 ^ X from rfl, pow_div2 X (by omega),
      pow_div2 _ Nat.one_le_two_pow]
  have hQQ : Qk (k + 2) * Qk (k + 2) = 2 ^ (2 * lqv) := by
    show 2 ^ lqv * 2 ^ lqv = _
    rw [← pow_add, two_mul]
  have hPv : 1 ≤ Pv := P.Pfull_pos _
  have hl1 : 1 ≤ lqv := Nat.one_le_two_pow
  -- the exponent
  have ta := tower_a X h16
  have hXh' := @Nat.one_le_two_pow (X / 2)
  have hX1 := two_pow_sub_one X (by omega)
  have hX2' := two_pow_sub_two X (by omega)
  have hg : 2 ^ (X / 2 + 1) + 1 ≤ A := by omega
  have hg2 : 2 + 2 ^ (2 ^ (X / 2 + 1)) ≤ 2 ^ A := by
    have := pow_add_one_le (2 ^ (X / 2 + 1))
    have h2 : 2 ^ (2 ^ (X / 2 + 1) + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hg
    have h3 : 2 ≤ 2 ^ (2 ^ (X / 2 + 1)) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow))
    rw [pow_succ] at h2
    omega
  have hlp : 2 * lqv * (Pv - 1) ≤ 2 ^ A := by
    calc 2 * lqv * (Pv - 1) ≤ 4 * lqv * Pv := by
          have : Pv - 1 ≤ Pv := Nat.sub_le _ _
          calc 2 * lqv * (Pv - 1) ≤ 2 * lqv * Pv := Nat.mul_le_mul_left _ this
            _ ≤ 4 * lqv * Pv := by gcongr; norm_num
      _ ≤ _ := h4
  have hA1 : A + 1 < 2 ^ (X - 1) - 1 := by
    have : X < 2 ^ (X - 1) := by
      have := two_pow_sub_one X (by omega)
      have := ta
      omega
    omega
  have hE : 2 + 2 ^ (2 ^ (X / 2 + 1)) + 2 * lqv * (Pv - 1) < 2 ^ (2 ^ (X - 1) - 1) := by
    have h1 : 2 ^ (A + 1) < 2 ^ (2 ^ (X - 1) - 1) := Nat.pow_lt_pow_right (by norm_num) hA1
    have h2 : 2 ^ (A + 1) = 2 * 2 ^ A := by rw [pow_succ]; ring
    omega
  rw [hBk, hQQ]
  calc 4 * P.Jb (k + 2) * Hbar (k + 2) * (2 ^ (2 * lqv)) ^ (Pv - 1)
      = 4 * (P.Jb (k + 2) * Hbar (k + 2)) * 2 ^ (2 * lqv * (Pv - 1)) := by
        rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 * 2 ^ (2 ^ (2 ^ (X / 2 + 1))) * 2 ^ (2 * lqv * (Pv - 1)) := by
        gcongr
        · norm_num
        · omega
    _ = 2 ^ (2 + 2 ^ (2 ^ (X / 2 + 1)) + 2 * lqv * (Pv - 1)) := by rw [← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by norm_num) hE

theorem epsL_le (k : ℕ) : P.epsL k ≤ 4 * lq k * P.Pfull k := by
  unfold epsL
  have hP : 1 ≤ P.Pfull k := P.Pfull_pos k
  have hl : 1 ≤ lq k := Nat.one_le_two_pow
  obtain ⟨P', hP'⟩ : ∃ P', P.Pfull k = P' + 1 := ⟨P.Pfull k - 1, by omega⟩
  rw [hP', Nat.add_sub_cancel]
  nlinarith

theorem littleO_epsL : LittleO P.epsL := by
  intro D hD
  rw [eventually_atTop]
  refine ⟨P.c0 + D + 2, fun ℓ hℓ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  have hex := ex_ge k
  have hk : P.c0 ≤ ex k := by omega
  have h4 := P.key4 k hk
  set X := ex (k + 1)
  have hX := ex_ge (k + 1)
  have hDX : D ≤ 2 ^ X := le_trans (by omega) (Nat.lt_two_pow_self (n := X)).le
  have hBk : Bk (k + 2) = 2 ^ (2 ^ (X - 1)) := by
    unfold Bk; rw [show ex (k + 2) = 2 ^ X from rfl, pow_div2 X (by omega)]
  have hX1 : X ≤ 2 ^ (X - 1) := by
    have := two_pow_sub_one X (by omega)
    have := two_pow_sub_two X (by omega)
    have := tower_a X (by omega)
    have := @Nat.one_le_two_pow (X / 2)
    omega
  rw [hBk]
  calc D * P.epsL (k + 2) ≤ 2 ^ X * 2 ^ (2 ^ (X - 1) - X) :=
        Nat.mul_le_mul hDX (le_trans (P.epsL_le _) h4)
    _ = 2 ^ (2 ^ (X - 1)) := by rw [← pow_add]; congr 1; omega

/-! ## The count of the exceptions (real estimates) -/

def c3 : ℕ := ⌈(P.K + 2 : ℝ) * 16 / (3 * P.δ)⌉₊

def N1 : ℕ := Classical.choose (eventually_atTop.mp
  (eventually_poly_le_exp 1 (3 * P.δ / 16) (by have := P.δ_pos; positivity)))

theorem N1_spec (n : ℕ) (hn : P.N1 ≤ n) : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (3 * P.δ / 16 * n) := by
  have h := Classical.choose_spec (eventually_atTop.mp
    (eventually_poly_le_exp 1 (3 * P.δ / 16) (by have := P.δ_pos; positivity))) n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  nlinarith

theorem cnt_at (k : ℕ) (hk : P.c0 ≤ ex k) (hk3 : P.c3 ≤ ex k) (n : ℕ)
    (hn : P.Ac * Nk (k + 1) ≤ n) (hn1 : P.N1 ≤ n) :
    ((n + 1 : ℝ) * P.Jb (k + 1) * (P.K * (P.cap (k + 1) + 1) ^ P.K)) * 2 ^ (P.b' * n) ≤
      2 ^ (P.d * n) := by
  set X := ex k
  have hδ := P.δ_pos
  set g := 2 ^ (X / 2 + 1)
  have hc := P.cap_bound k hk
  have hJ : P.Jb (k + 1) ≤ P.cap (k + 1) + 1 := by
    have := P.JbHbar_le_cap (k + 1)
    have := Hbar_pos (k + 1)
    nlinarith
  have hK := P.K_le_cap (k + 1)
  -- natural-number part
  have hnat : P.Jb (k + 1) * (P.K * (P.cap (k + 1) + 1) ^ P.K) ≤ 2 ^ (2 ^ g * (P.K + 2)) := by
    calc P.Jb (k + 1) * (P.K * (P.cap (k + 1) + 1) ^ P.K)
        ≤ (P.cap (k + 1) + 1) * ((P.cap (k + 1) + 1) * (P.cap (k + 1) + 1) ^ P.K) := by gcongr
      _ = (P.cap (k + 1) + 1) ^ (P.K + 2) := by ring
      _ ≤ (2 ^ (2 ^ g)) ^ (P.K + 2) := Nat.pow_le_pow_left hc _
      _ = _ := by rw [← pow_mul]
  -- the exponent is at most `(3δ/16) n`
  have h16 : 16 ≤ X := by unfold c0 at hk; omega
  have hXg : X + g ≤ 2 ^ X := by
    have := tower_a X h16
    have := two_pow_sub_two X (by omega)
    omega
  have hgN : P.c3 * 2 ^ g ≤ n := by
    have hX2 : X < 2 ^ X := Nat.lt_two_pow_self
    calc P.c3 * 2 ^ g ≤ 2 ^ X * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (X + g) := by rw [pow_add]
      _ ≤ 2 ^ (2 ^ X) := Nat.pow_le_pow_right (by norm_num) hXg
      _ = Nk (k + 1) := rfl
      _ ≤ P.Ac * Nk (k + 1) := Nat.le_mul_of_pos_left _ P.Ac_pos
      _ ≤ n := hn
  have hc3 : (P.K + 2 : ℝ) ≤ 3 * P.δ / 16 * P.c3 := by
    have := Nat.le_ceil ((P.K + 2 : ℝ) * 16 / (3 * P.δ))
    unfold c3
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hexpo : ((2 ^ g * (P.K + 2) : ℕ) : ℝ) ≤ 3 * P.δ / 16 * n := by
    have h1 : ((P.c3 * 2 ^ g : ℕ) : ℝ) ≤ n := by exact_mod_cast hgN
    push_cast at h1 ⊢
    have h2 : (0 : ℝ) ≤ 2 ^ g := by positivity
    nlinarith
  have hreal : ((P.Jb (k + 1) : ℝ) * (P.K * (P.cap (k + 1) + 1) ^ P.K)) ≤
      (2 : ℝ) ^ (3 * P.δ / 16 * n) := by
    have h1 : ((P.Jb (k + 1) * (P.K * (P.cap (k + 1) + 1) ^ P.K) : ℕ) : ℝ) ≤
        ((2 ^ (2 ^ g * (P.K + 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h1
    calc _ ≤ (2 : ℝ) ^ (2 ^ g * (P.K + 2)) := h1
      _ = (2 : ℝ) ^ (((2 ^ g * (P.K + 2) : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]; (try push_cast); (try ring)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpo
  have hn' := P.N1_spec n hn1
  have hd : P.d * n = 3 * P.δ / 16 * n + 3 * P.δ / 16 * n + P.b' * n := by
    unfold δ b' δ; ring
  rw [hd, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
  have hpos : (0 : ℝ) < 2 ^ (P.b' * n) := by positivity
  calc ((n + 1 : ℝ) * P.Jb (k + 1) * (P.K * (P.cap (k + 1) + 1) ^ P.K)) * 2 ^ (P.b' * n)
      = ((n + 1 : ℝ) * ((P.Jb (k + 1) : ℝ) * (P.K * (P.cap (k + 1) + 1) ^ P.K))) *
        2 ^ (P.b' * n) := by ring
    _ ≤ (2 ^ (3 * P.δ / 16 * n) * 2 ^ (3 * P.δ / 16 * n)) * 2 ^ (P.b' * n) := by
        gcongr
        all_goals first | positivity | linarith [hn', hreal]

/-! ## Cost, separation, precision -/

def M1 : ℕ := ⌈8 / P.δ⌉₊ + P.K + 10

theorem card_meshPairs (j : ℕ) : (P.meshPairs j).card ≤ (2 ^ P.prec j + 1) ^ 2 := by
  unfold meshPairs
  calc _ ≤ (range (2 ^ P.prec j + 1) ×ˢ range (2 ^ P.prec j + 1)).card := card_filter_le _ _
    _ = _ := by rw [card_product, card_range]; ring

theorem cost_at (m : ℕ) (hm : P.M1 ≤ m) :
    (2 ^ (⌈P.q * m⌉₊ + 3) + 1) ^ 2 < P.dm m ^ P.K := by
  have hδ := P.δ_pos
  have hq := P.q_pos
  set β := P.b' - P.b with hβdef
  have hβ : β = P.δ / 8 := P.b'_sub_b
  have hβpos : 0 < β := by rw [hβ]; positivity
  have hKβ : 2 * P.q + 2 < P.K * β := by
    have := P.K_gt
    rwa [div_lt_iff₀ hβpos] at this
  have hm8 : (8 / P.δ : ℝ) ≤ m := by
    have := Nat.le_ceil (8 / P.δ)
    have h2 : (⌈8 / P.δ⌉₊ : ℝ) ≤ m := by exact_mod_cast (show ⌈8 / P.δ⌉₊ ≤ m by unfold M1 at hm; omega)
    linarith
  have hβm : 1 ≤ β * m := by
    rw [hβ]
    rw [div_le_iff₀ hδ] at hm8
    linarith
  have hmK : (P.K : ℝ) + 10 ≤ m := by
    have : P.K + 10 ≤ m := by unfold M1 at hm; omega
    exact_mod_cast this
  -- lower bound for `dm m`
  have hpow2 : (2 : ℝ) ≤ 2 ^ (β * m) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβm
  have hdm : (2 : ℝ) ^ (β * m - 1) ≤ P.dm m := by
    have h1 := Nat.sub_one_lt_floor ((2 : ℝ) ^ (β * m))
    have h2 : (2 : ℝ) ^ (β * m - 1) = 2 ^ (β * m) / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    unfold dm
    rw [h2]
    linarith
  have hdmK : (2 : ℝ) ^ ((β * m - 1) * P.K) ≤ (P.dm m : ℝ) ^ P.K := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hdm _
  -- upper bound for the mesh
  have hceil : (⌈P.q * m⌉₊ : ℝ) < P.q * m + 1 := Nat.ceil_lt_add_one (by positivity)
  set p := ⌈P.q * m⌉₊ + 3
  have hp : (p : ℝ) < P.q * m + 4 := by simp only [p]; push_cast; linarith
  have hmesh : ((2 ^ p + 1) ^ 2 : ℕ) ≤ 2 ^ (2 * p + 2) := by
    have := @Nat.one_le_two_pow p
    calc (2 ^ p + 1) ^ 2 ≤ (2 * 2 ^ p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 2 ^ (2 * p + 2) := by rw [mul_pow, ← pow_mul, pow_add]; ring
  have hlt : (2 : ℝ) ^ ((2 * p + 2 : ℕ) : ℝ) < 2 ^ ((β * m - 1) * P.K) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have : (((2 ^ p + 1) ^ 2 : ℕ) : ℝ) < ((P.dm m ^ P.K : ℕ) : ℝ) := by
    calc (((2 ^ p + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (2 * p + 2) : ℕ) : ℝ) := by exact_mod_cast hmesh
      _ = (2 : ℝ) ^ ((2 * p + 2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; (try push_cast); (try ring)
      _ < _ := hlt
      _ ≤ _ := by push_cast; exact hdmK
  exact_mod_cast this

theorem bs_of_grp {ℓ j : ℕ} (hj : j ∈ P.grp ℓ) : ℓ ≤ P.bs j ∧ Nk ℓ ≤ P.bs j ∧
    P.Ac * Nk ℓ ≤ P.bs j := by
  have h := (mem_filter.mp hj).2.1
  have h1 : Nk ℓ ≤ P.Ac * Nk ℓ := Nat.le_mul_of_pos_left _ P.Ac_pos
  exact ⟨le_trans (le_Nk ℓ) (le_trans h1 h), le_trans h1 h, h⟩

theorem sep_all (ℓ : ℕ) : ∀ j ∈ P.grp ℓ,
    (2 : ℝ) ^ (-(P.eps * P.bs j)) / 2 ≤ 1 / 2 ^ Nk ℓ := by
  intro j hj
  obtain ⟨_, _, h⟩ := P.bs_of_grp hj
  have he := P.eps_Ac
  have hep := P.eps_pos
  have hN : (Nk ℓ : ℝ) ≤ P.eps * P.bs j := by
    have h1 : (P.Ac : ℝ) * Nk ℓ ≤ P.bs j := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ Nk ℓ := Nat.cast_nonneg _
    nlinarith
  have h3 : (2 : ℝ) ^ (-(P.eps * P.bs j)) ≤ 2 ^ (-(Nk ℓ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (2 : ℝ) ^ (-(Nk ℓ : ℝ)) = 1 / 2 ^ Nk ℓ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have h5 : (0 : ℝ) ≤ 2 ^ (-(P.eps * P.bs j)) := by positivity
  rw [← h4]
  linarith

theorem prec_all (ℓ : ℕ) : ∀ j ∈ P.grp ℓ, Nk ℓ ≤ P.prec j := by
  intro j hj
  obtain ⟨_, h, _⟩ := P.bs_of_grp hj
  unfold prec
  have : P.bs j ≤ ⌈P.q * P.bs j⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc ((P.bs j : ℕ) : ℝ) ≤ P.q * P.bs j := by
          have := P.q_gt_one
          have : (0 : ℝ) ≤ P.bs j := Nat.cast_nonneg _
          nlinarith
      _ ≤ _ := Nat.le_ceil _
  omega

theorem Jb_spec (ℓ j : ℕ) (h : P.bs j < P.Ac * Nk (ℓ + 1)) : j < P.Jb ℓ := by
  by_contra hc
  push Not at hc
  apply absurd h
  push Not
  unfold bs bucketStart
  apply Nat.le_floor
  have hq := P.q_gt_one
  have h1 : (2 : ℝ) ^ (P.Ac + Nk ℓ + 1) ≤ P.q ^ j := by
    calc (2 : ℝ) ^ (P.Ac + Nk ℓ + 1) ≤ P.q ^ (P.s0 * (P.Ac + Nk ℓ + 1)) := P.q_pow_ge _
      _ ≤ P.q ^ j := pow_le_pow_right₀ hq.le hc
  have h2 : P.Ac * Nk (ℓ + 1) ≤ 2 ^ (P.Ac + Nk ℓ + 1) := by
    have h3 : P.Ac < 2 ^ (P.Ac + 1) := lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    calc P.Ac * Nk (ℓ + 1) ≤ 2 ^ (P.Ac + 1) * 2 ^ Nk ℓ := Nat.mul_le_mul_right _ h3.le
      _ = 2 ^ (P.Ac + Nk ℓ + 1) := by rw [← pow_add]; ring_nf
  calc ((P.Ac * Nk (ℓ + 1) : ℕ) : ℝ) ≤ ((2 ^ (P.Ac + Nk ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    _ = (2 : ℝ) ^ (P.Ac + Nk ℓ + 1) := by push_cast; ring
    _ ≤ _ := h1

/-! ## Theorem 6 -/

theorem good_eventually : ∃ ℓ0, (∀ ℓ ≥ ℓ0, P.Good ℓ) ∧
    (∀ ℓ ≥ ℓ0, ∀ n : ℕ, P.Ac * Nk ℓ ≤ n →
      ((n + 1 : ℝ) * P.Jb ℓ * (P.K * (P.cap ℓ + 1) ^ P.K)) * 2 ^ (P.b' * n) ≤ 2 ^ (P.d * n)) ∧
    (∀ ℓ ≥ ℓ0, ∀ j ∈ P.grp ℓ, ∀ I0 ⊆ P.meshPairs j,
      ((P.Mark j I0).card : ℝ) ≤ 2 ^ (P.b' * P.bs j)) := by
  obtain ⟨M0, hM0⟩ := P.mark_bound
  refine ⟨P.Krate + P.A.L P.i₀ + P.k0 + P.c0 + P.c3 + P.M1 + P.N1 + M0 + 2, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
    have hex := ex_ge k
    have hk : P.c0 ≤ ex k := by omega
    have hk1 : P.c0 ≤ ex (k + 1) := le_trans hk (ex_mono (Nat.le_succ k))
    exact {
      rate := by omega
      act := by omega
      avoid := by omega
      qcap := P.qcap_at (k + 1) hk1
      room := P.room_at k hk
      cost := fun j hj => by
        have := P.bs_of_grp hj
        exact lt_of_le_of_lt (P.card_meshPairs j) (P.cost_at _ (by have := le_Nk (k + 2); omega))
      sep := P.sep_all _
      prec := P.prec_all _ }
  · intro ℓ hℓ n hn
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have hex := ex_ge k
    have h1 : Nk (k + 1) ≤ P.Ac * Nk (k + 1) := Nat.le_mul_of_pos_left _ P.Ac_pos
    have h2 := le_Nk (k + 1)
    exact P.cnt_at k (by omega) (by omega) n hn (by omega)
  · intro ℓ hℓ j hj I0 hI0
    have := P.bs_of_grp hj
    exact hM0 j (by omega) I0 hI0

/-- **Theorem 6 for one setup**, when every exception code is available. -/
theorem main (hcodes : ∀ ℓ0 (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ), P.excCode ℓ0 hG ∈ P.codes) :
    ∃ y ∈ P.Y, ∃ T' : Tables I, Thinning P.T T' ∧
    (∃ ε, LittleO ε ∧ LossBound P.T T' ε) ∧
    ∃ q > (1 : ℝ), ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest P.R q P.C P.c y x j := by
  obtain ⟨ℓ0, hG, hcnt, hMark⟩ := P.good_eventually
  exact P.conclusion ℓ0 hG (fun k _ => two_le_Qk k) hMark hcnt P.littleO_epsL P.Jb_spec
    (hcodes ℓ0 hG)

end Setup

/-- A selector on the subsets of a set of the plane (by choice; `tableLemma` only). -/
def choiceSel (S : Set (ℝ × ℝ)) : ℝ × ℝ := if h : S.Nonempty then h.some else 0

theorem choiceSel_mem (S : Set (ℝ × ℝ)) (h : S.Nonempty) : choiceSel S ∈ S := by
  unfold choiceSel
  rw [dif_pos h]
  exact h.some_mem

/-- **Theorem 6 (table lemma)**, proved. -/
theorem tableLemma : TableLemma := by
  intro I _ _ _ i₀ least T A R rate avoid C t hC ht ht1 c hc Y hY hd
  obtain ⟨d, hd, hYd⟩ := hd
  exact (Setup.mk i₀ least T A R rate avoid C t hC ht ht1 c hc Y hY choiceSel
    (fun S _ h => choiceSel_mem S h) d hd Set.univ (fun e _ he => hYd e he)).main
    (fun _ _ => Set.mem_univ _)

end

end E1154
