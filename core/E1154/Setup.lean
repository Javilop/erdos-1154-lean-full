import Mathlib
import E1154.Closure

/-!
# The data of Theorem 6 and the constants of §2 and §4

`Setup I` bundles the hypotheses of `TableLemma` for one table system, with two data
fields: a selector `sel` on subsets of `Y` (used by the process instead of a choice) and the
set `codes` of available plane codes in the dimension hypothesis `hYd`. The constants
follow the paper: `δ = d - 2t`, `q = 1 + δ/(16t)`, `ε = δ/32`, `b = 2t + δ/2`,
`b' = 2t + 5δ/8`, `b'' = 2t + 3δ/4`, so that `2qt + 4ε < b < b' < b'' < d` (equation (exps));
`K > (2q+2)/(b'-b)` (equation (K)); `A > 4/ε`; `Q_ℓ = 2^{N_ℓ^{1/4}}`;
`C_ℓ = J_ℓ³ H̄_ℓ² (K-1)` with explicit upper bounds `J_ℓ`, `H̄_ℓ` for the number of buckets
and the number of low codes.
-/

open Set Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

/-- The hypotheses of the table lemma. -/
structure Setup (I : Type) [LinearOrder I] where
  i₀ : I
  least : ∀ i, i₀ ≤ i
  T : Tables I
  A : Activation T
  R : Reading I
  rate : Rate T A
  avoid : AvoidWords T R i₀
  C : ℝ
  t : ℝ
  hC : 0 < C
  ht : 0 < t
  ht1 : t < 1
  c : LineCode
  hc : HasExponent c t
  Y : Set (ℝ × ℝ)
  hY : Y ⊆ box C
  /-- A selector on the subsets of `Y` (data: the process picks its parameters with it). -/
  sel : Set (ℝ × ℝ) → ℝ × ℝ
  sel_mem : ∀ S ⊆ Y, S.Nonempty → sel S ∈ S
  d : ℝ
  hd : 2 * t < d
  /-- The plane codes available (all codes for `tableLemma`; the codes of a model for the
  relative form `tableLemma_rel`). -/
  codes : Set PlaneCode
  hYd : ∀ e ∈ codes, HasExponent e d → ¬ Y ⊆ limsupSet cell2 e

/-- `log₂ Q_k = N_k^{1/4}`. -/
def lq (k : ℕ) : ℕ := 2 ^ (ex k / 4)

/-- `Q_k = 2^{N_k^{1/4}}`. -/
def Qk (k : ℕ) : ℕ := 2 ^ lq k

theorem Qk_pos (k : ℕ) : 0 < Qk k := by unfold Qk; positivity

theorem one_le_Qk (k : ℕ) : 1 ≤ Qk k := Qk_pos k

/-- Upper bound for the number of low codes at group `ℓ`. -/
def Hbar (ℓ : ℕ) : ℕ := (2 ^ Nk (ℓ - 1) + 1) ^ (2 ^ Bk (ℓ - 1) * (ℓ * ℓ))

namespace Setup

variable {I : Type} [LinearOrder I] (P : Setup I)

def δ : ℝ := P.d - 2 * P.t
def q : ℝ := 1 + P.δ / (16 * P.t)
def eps : ℝ := P.δ / 32
def b : ℝ := 2 * P.t + P.δ / 2
def b' : ℝ := 2 * P.t + 5 * P.δ / 8
def b'' : ℝ := 2 * P.t + 3 * P.δ / 4
def K : ℕ := ⌈(2 * P.q + 2) / (P.b' - P.b)⌉₊ + 1
def Ac : ℕ := ⌈4 / P.eps⌉₊ + 1
/-- `q^{s₀} ≥ 2`. -/
def s0 : ℕ := ⌈1 / (P.q - 1)⌉₊ + 1
/-- Every bucket of group `ℓ` has index `< J_ℓ`. -/
def Jb (ℓ : ℕ) : ℕ := P.s0 * (P.Ac + Nk ℓ + 1)
/-- The epoch cap `C_ℓ`. -/
def cap (ℓ : ℕ) : ℕ := P.Jb ℓ ^ 3 * Hbar ℓ ^ 2 * (P.K - 1)
/-- `∏_{j<k} (1 + C_j)`. -/
def Pfull (k : ℕ) : ℕ := ∏ j ∈ range k, (1 + P.cap j)
/-- The final loss exponent `2 log Q_k (∏ - 1) + 1 + log Q_k`. -/
def epsL (k : ℕ) : ℕ := 2 * lq k * (P.Pfull k - 1) + 1 + lq k

theorem δ_pos : 0 < P.δ := by unfold δ; linarith [P.hd]

theorem q_gt_one : 1 < P.q := by
  unfold q
  have := P.δ_pos
  have := P.ht
  have : 0 < P.δ / (16 * P.t) := by positivity
  linarith

theorem q_pos : 0 < P.q := by linarith [P.q_gt_one]

theorem eps_pos : 0 < P.eps := by unfold eps; linarith [P.δ_pos]

theorem two_q_t : 2 * P.q * P.t = 2 * P.t + P.δ / 8 := by
  unfold q
  have := P.ht.ne'
  field_simp
  ring

theorem exps1 : 2 * P.q * P.t + 4 * P.eps < P.b := by
  rw [two_q_t]; unfold eps b; linarith [P.δ_pos]

theorem exps2 : P.b < P.b' := by unfold b b'; linarith [P.δ_pos]
theorem exps3 : P.b' < P.b'' := by unfold b' b''; linarith [P.δ_pos]
theorem exps4 : P.b'' < P.d := by unfold b'' δ; linarith [P.hd]
theorem b_pos : 0 < P.b := by unfold b; linarith [P.δ_pos, P.ht]
theorem b'_sub_b : P.b' - P.b = P.δ / 8 := by unfold b b'; ring

theorem K_gt : (2 * P.q + 2) / (P.b' - P.b) < P.K := by
  unfold K
  push_cast
  linarith [Nat.le_ceil ((2 * P.q + 2) / (P.b' - P.b))]

theorem K_ge_two : 2 ≤ P.K := by
  have h1 : 0 < (2 * P.q + 2) / (P.b' - P.b) := by
    apply div_pos
    · linarith [P.q_pos]
    · linarith [P.exps2]
  unfold K
  have : 0 < ⌈(2 * P.q + 2) / (P.b' - P.b)⌉₊ := Nat.ceil_pos.mpr h1
  omega

theorem Ac_gt : 4 / P.eps < P.Ac := by
  unfold Ac
  push_cast
  linarith [Nat.le_ceil (4 / P.eps)]

theorem Ac_pos : 0 < P.Ac := by unfold Ac; omega

theorem eps_Ac : 4 < P.eps * P.Ac := by
  have h := P.Ac_gt
  have he := P.eps_pos
  rw [div_lt_iff₀ he] at h
  linarith

/-- `q^{s₀} ≥ 2`. -/
theorem q_pow_s0 : (2 : ℝ) ≤ P.q ^ P.s0 := by
  have hq := P.q_gt_one
  have h1 : 0 < P.q - 1 := by linarith
  have hs : 1 / (P.q - 1) ≤ (P.s0 : ℝ) := by
    unfold s0; push_cast; linarith [Nat.le_ceil (1 / (P.q - 1))]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ P.q - 1 by linarith) P.s0
  have : (1 : ℝ) ≤ P.s0 * (P.q - 1) := by
    rw [div_le_iff₀ h1] at hs; linarith
  calc (2 : ℝ) ≤ 1 + P.s0 * (P.q - 1) := by linarith
    _ ≤ (1 + (P.q - 1)) ^ P.s0 := hb
    _ = P.q ^ P.s0 := by ring_nf

theorem q_pow_ge (r : ℕ) : (2 : ℝ) ^ r ≤ P.q ^ (P.s0 * r) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) P.q_pow_s0 r

end Setup

end

end E1154
