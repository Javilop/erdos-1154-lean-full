import E1154.CTM.FinCode

/-!
# Linear inequalities between reals given by dyadic cuts (WP5)

A real `x` is given to an arithmetical definition by the oracle of its dyadic lower cut: the set of
codes `⟪a, ⟪b, n⟫⟫` with `(a - b) / 2 ^ n < x` (`IsCutCode`). This is the coding `realCode` of
`ctm/E1154/CTM/Reals.lean` (WP1) read through the numbers of `ℕ × ℕ × ℕ`.

For reals `y₁, y₂` given by cut oracles, a dyadic `X ≥ 0` and a rational `U`, the inequalities
`y₁ X + y₂ ≤ U` and `U ≤ y₁ X + y₂` are arithmetical in the oracles, uniformly in the codes of
`X` and `U` (`arith_upper`, `arith_lower`). These are the inequalities of the hit test.

Search record (25 Dec 2026): Mathlib has density of dyadic rationals only through general
`exists_rat_btwn` and `Archimedean` lemmas; no arithmetical coding of reals. WP1's
`ctm/E1154/CTM/RealsCut.lean` defines the cut coding on the set-theoretic side (Lean 4.37, with
topology-by-example), which core cannot import; here only its characterisation is used, so the
two meet through `IsCutCode`.
-/

namespace E1154.CTM

/-- The dyadic number with code `(a, b, n)`. -/
noncomputable def dyv (a b n : ℕ) : ℝ := ((a : ℝ) - b) / 2 ^ n

/-- `S` is the oracle of the dyadic lower cut of `x`. -/
def IsCutCode (S : Set ℕ) (x : ℝ) : Prop :=
  ∀ a b n : ℕ, Nat.pair a (Nat.pair b n) ∈ S ↔ dyv a b n < x

/-- Dyadic numbers are dense. -/
theorem exists_dyv_btwn {x y : ℝ} (h : x < y) : ∃ a b n : ℕ, x < dyv a b n ∧ dyv a b n < y := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (y - x)) (by norm_num : (1 : ℝ) < 2)
  have hyx : 0 < y - x := sub_pos.mpr h
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  set m : ℤ := ⌊x * 2 ^ n⌋ + 1
  have hm1 : x * 2 ^ n < m := by simp only [m, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one _
  have hm2 : (m : ℝ) ≤ x * 2 ^ n + 1 := by
    simp only [m, Int.cast_add, Int.cast_one]; linarith [Int.floor_le (x * 2 ^ n)]
  have h1 : 1 < (y - x) * 2 ^ n := by
    rw [div_lt_iff₀ hyx] at hn; linarith
  refine ⟨m.toNat, (-m).toNat, n, ?_, ?_⟩
  · have : ((m.toNat : ℕ) : ℝ) - ((-m).toNat : ℕ) = m := by
      have := Int.toNat_sub_toNat_neg m
      exact_mod_cast this
    rw [dyv, this, lt_div_iff₀ h2n]; exact hm1
  · have : ((m.toNat : ℕ) : ℝ) - ((-m).toNat : ℕ) = m := by
      have := Int.toNat_sub_toNat_neg m
      exact_mod_cast this
    rw [dyv, this, div_lt_iff₀ h2n]; nlinarith

/-- A dyadic number above `x`, through the cut. -/
theorem lt_dyv_iff {S : Set ℕ} {x : ℝ} (hS : IsCutCode S x) (a b n : ℕ) :
    x < dyv a b n ↔ ∃ a' b' n', dyv a' b' n' < dyv a b n ∧ Nat.pair a' (Nat.pair b' n') ∉ S := by
  constructor
  · intro h
    obtain ⟨a', b', n', h1, h2⟩ := exists_dyv_btwn h
    exact ⟨a', b', n', h2, by rw [hS]; exact not_lt.mpr h1.le⟩
  · rintro ⟨a', b', n', h1, h2⟩
    rw [hS, not_lt] at h2
    exact lt_of_le_of_lt h2 h1

/-- Upper bounds of `y₁ X + y₂` for `X ≥ 0`, through the cuts. -/
theorem upper_iff {S₁ S₂ : Set ℕ} {y₁ y₂ : ℝ} (h₁ : IsCutCode S₁ y₁) (h₂ : IsCutCode S₂ y₂)
    {X U : ℝ} (hX : 0 ≤ X) : y₁ * X + y₂ ≤ U ↔ ∀ a₁ b₁ n₁ a₂ b₂ n₂ : ℕ,
      Nat.pair a₁ (Nat.pair b₁ n₁) ∈ S₁ → Nat.pair a₂ (Nat.pair b₂ n₂) ∈ S₂ →
        dyv a₁ b₁ n₁ * X + dyv a₂ b₂ n₂ ≤ U := by
  constructor
  · intro h a₁ b₁ n₁ a₂ b₂ n₂ m₁ m₂
    rw [h₁] at m₁; rw [h₂] at m₂
    nlinarith [mul_le_mul_of_nonneg_right m₁.le hX]
  · intro h
    by_contra hlt
    push Not at hlt
    set ε := (y₁ * X + y₂ - U) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨a₁, b₁, n₁, l₁, u₁⟩ := exists_dyv_btwn (show y₁ - ε / (X + 1) < y₁ by
      have : 0 < ε / (X + 1) := div_pos hε0 (by linarith); linarith)
    obtain ⟨a₂, b₂, n₂, l₂, u₂⟩ := exists_dyv_btwn (show y₂ - ε < y₂ by linarith)
    have key := h a₁ b₁ n₁ a₂ b₂ n₂ ((h₁ _ _ _).mpr u₁) ((h₂ _ _ _).mpr u₂)
    have hX1 : 0 < X + 1 := by linarith
    have e1 : (y₁ - ε / (X + 1)) * X ≤ dyv a₁ b₁ n₁ * X := mul_le_mul_of_nonneg_right l₁.le hX
    have e2 : ε / (X + 1) * X ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hX1]; nlinarith
    nlinarith

/-- Lower bounds of `y₁ X + y₂` for `X ≥ 0`, through the cuts. -/
theorem lower_iff {S₁ S₂ : Set ℕ} {y₁ y₂ : ℝ} (h₁ : IsCutCode S₁ y₁) (h₂ : IsCutCode S₂ y₂)
    {X L : ℝ} (hX : 0 ≤ X) : L ≤ y₁ * X + y₂ ↔ ∀ a₁ b₁ n₁ a₂ b₂ n₂ : ℕ,
      y₁ < dyv a₁ b₁ n₁ → y₂ < dyv a₂ b₂ n₂ → L ≤ dyv a₁ b₁ n₁ * X + dyv a₂ b₂ n₂ := by
  constructor
  · intro h a₁ b₁ n₁ a₂ b₂ n₂ m₁ m₂
    nlinarith [mul_le_mul_of_nonneg_right m₁.le hX]
  · intro h
    by_contra hlt
    push Not at hlt
    set ε := (L - (y₁ * X + y₂)) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨a₁, b₁, n₁, l₁, u₁⟩ := exists_dyv_btwn (show y₁ < y₁ + ε / (X + 1) by
      have : 0 < ε / (X + 1) := div_pos hε0 (by linarith); linarith)
    obtain ⟨a₂, b₂, n₂, l₂, u₂⟩ := exists_dyv_btwn (show y₂ < y₂ + ε by linarith)
    have key := h a₁ b₁ n₁ a₂ b₂ n₂ l₁ l₂
    have hX1 : 0 < X + 1 := by linarith
    have e1 : dyv a₁ b₁ n₁ * X ≤ (y₁ + ε / (X + 1)) * X := mul_le_mul_of_nonneg_right u₁.le hX
    have e2 : ε / (X + 1) * X ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hX1]; nlinarith
    nlinarith

/-! ## Comparisons of dyadic and rational numbers in natural numbers -/

/-- `dyv a₁ b₁ n₁ * (w / 2^p) + dyv a₂ b₂ n₂ ≤ (u₁ - u₂) / u₃`, cleared of denominators. -/
def cmpLe (a₁ b₁ n₁ a₂ b₂ n₂ w p u₁ u₂ u₃ : ℕ) : Prop :=
  a₁ * w * 2 ^ n₂ * u₃ + a₂ * 2 ^ (n₁ + p) * u₃ + u₂ * 2 ^ (n₁ + p + n₂) ≤
    b₁ * w * 2 ^ n₂ * u₃ + b₂ * 2 ^ (n₁ + p) * u₃ + u₁ * 2 ^ (n₁ + p + n₂)

theorem cmpLe_iff (a₁ b₁ n₁ a₂ b₂ n₂ w p u₁ u₂ u₃ : ℕ) (hu : 0 < u₃) :
    cmpLe a₁ b₁ n₁ a₂ b₂ n₂ w p u₁ u₂ u₃ ↔
      dyv a₁ b₁ n₁ * ((w : ℝ) / 2 ^ p) + dyv a₂ b₂ n₂ ≤ ((u₁ : ℝ) - u₂) / u₃ := by
  unfold cmpLe dyv
  have h1 : (0 : ℝ) < 2 ^ n₁ := by positivity
  have h2 : (0 : ℝ) < 2 ^ n₂ := by positivity
  have h3 : (0 : ℝ) < 2 ^ p := by positivity
  have h4 : (0 : ℝ) < u₃ := by exact_mod_cast hu
  rw [div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) h4, ← Nat.cast_le (α := ℝ)]
  push_cast
  simp only [pow_add]
  constructor <;> intro h <;> linarith

end E1154.CTM

namespace E1154.CTM

/-- `(u₁ - u₂) / u₃ ≤ dyv a₁ b₁ n₁ * (w / 2^p) + dyv a₂ b₂ n₂`, cleared of denominators. -/
def cmpGe (a₁ b₁ n₁ a₂ b₂ n₂ w p u₁ u₂ u₃ : ℕ) : Prop :=
  u₁ * 2 ^ (n₁ + p + n₂) + b₁ * w * 2 ^ n₂ * u₃ + b₂ * 2 ^ (n₁ + p) * u₃ ≤
    u₂ * 2 ^ (n₁ + p + n₂) + a₁ * w * 2 ^ n₂ * u₃ + a₂ * 2 ^ (n₁ + p) * u₃

theorem cmpGe_iff (a₁ b₁ n₁ a₂ b₂ n₂ w p u₁ u₂ u₃ : ℕ) (hu : 0 < u₃) :
    cmpGe a₁ b₁ n₁ a₂ b₂ n₂ w p u₁ u₂ u₃ ↔
      ((u₁ : ℝ) - u₂) / u₃ ≤ dyv a₁ b₁ n₁ * ((w : ℝ) / 2 ^ p) + dyv a₂ b₂ n₂ := by
  unfold cmpGe dyv
  have h4 : (0 : ℝ) < u₃ := by exact_mod_cast hu
  rw [div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ h4 (by positivity), ← Nat.cast_le (α := ℝ)]
  push_cast
  simp only [pow_add]
  constructor <;> intro h <;> linarith

/-- `dyv a' b' n' < dyv a b n`, cleared of denominators. -/
def dltC (a' b' n' a b n : ℕ) : Prop := a' * 2 ^ n + b * 2 ^ n' < a * 2 ^ n' + b' * 2 ^ n

theorem dltC_iff (a' b' n' a b n : ℕ) : dltC a' b' n' a b n ↔ dyv a' b' n' < dyv a b n := by
  unfold dltC dyv
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem primrecPred_cmpLe : PrimrecPred fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ =>
    cmpLe p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  unfold cmpLe
  refine Primrec.nat_le.comp ?_ ?_ <;> arith [primrec_pow2']

theorem primrecPred_cmpGe : PrimrecPred fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ =>
    cmpGe p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  unfold cmpGe
  refine Primrec.nat_le.comp ?_ ?_ <;> arith [primrec_pow2']

theorem primrecPred_dltC : PrimrecPred fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    dltC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold dltC
  refine Primrec.nat_lt.comp ?_ ?_ <;> arith [primrec_pow2']

end E1154.CTM
