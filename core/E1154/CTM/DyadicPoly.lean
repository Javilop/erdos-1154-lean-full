import E1154.CTM.CutArith

/-!
# Nonempty sets cut out by finitely many continuous inequalities, through dyadic points (WP5)

A set `{y ∈ ℝ² | ∀ i, g i y ≤ 0}` with finitely many continuous `g i`, whose relaxations
`{y | ∀ i, g i y ≤ 1}` are bounded, is nonempty iff for every `k` some point with dyadic
coordinates satisfies all the inequalities up to `1/(k+1)` (`nonempty_iff_dyadic`). The right
side is arithmetical when the `g i` are affine with rational data, so the nonemptiness of
polygons such as `cell2 m Qd ∩ TwoHit j a` is arithmetical in the oracles (no rational vertex
is needed).

Search record (25 Dec 2026): Mathlib `IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`
(Cantor intersection) is used; density of dyadics is `exists_dyv_btwn` (`CutArith`).
-/

namespace E1154.CTM

open Set Filter Topology

/-- Dyadic points are dense in the plane: near every point there is one. -/
theorem exists_dyadic_near (y : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₁ b₁ n₁ a₂ b₂ n₂ : ℕ, |dyv a₁ b₁ n₁ - y.1| < ε ∧ |dyv a₂ b₂ n₂ - y.2| < ε := by
  obtain ⟨a₁, b₁, n₁, h1, h2⟩ := exists_dyv_btwn (show y.1 - ε < y.1 by linarith)
  obtain ⟨a₂, b₂, n₂, h3, h4⟩ := exists_dyv_btwn (show y.2 - ε < y.2 by linarith)
  exact ⟨a₁, b₁, n₁, a₂, b₂, n₂, by rw [abs_lt]; constructor <;> linarith,
    by rw [abs_lt]; constructor <;> linarith⟩

/-- **Nonemptiness through dyadic points.** -/
theorem nonempty_iff_dyadic {ι : Type*} [Finite ι] (g : ι → ℝ × ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) (B : ℝ)
    (hB : ∀ y : ℝ × ℝ, (∀ i, g i y ≤ 1) → |y.1| ≤ B ∧ |y.2| ≤ B) :
    (∃ y, ∀ i, g i y ≤ 0) ↔ ∀ k : ℕ, ∃ a₁ b₁ n₁ a₂ b₂ n₂ : ℕ,
      ∀ i, g i (dyv a₁ b₁ n₁, dyv a₂ b₂ n₂) ≤ 1 / (k + 1) := by
  constructor
  · rintro ⟨y, hy⟩ k
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    -- the open set where all relaxed inequalities hold strictly
    set U := ⋂ i, {z : ℝ × ℝ | g i z < 1 / (k + 1)}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt (hg i) continuous_const
    have hyU : y ∈ U := mem_iInter.mpr fun i => lt_of_le_of_lt (hy i) hk
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨a₁, b₁, n₁, a₂, b₂, n₂, h1, h2⟩ := exists_dyadic_near y hε
    refine ⟨a₁, b₁, n₁, a₂, b₂, n₂, fun i => ?_⟩
    have hmem : (dyv a₁ b₁ n₁, dyv a₂ b₂ n₂) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨h1, h2⟩
    exact (mem_iInter.mp hmem i).le
  · intro h
    set F : ℕ → Set (ℝ × ℝ) := fun k => {z | ∀ i, g i z ≤ 1 / (k + 1)}
    have hcl : ∀ k, IsClosed (F k) := fun k => by
      have : F k = ⋂ i, {z | g i z ≤ 1 / (k + 1)} := by ext z; simp [F]
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (hg i) continuous_const
    have hsub : ∀ k, F (k + 1) ⊆ F k := fun k z hz i => by
      have := hz i
      have h' : (1 : ℝ) / ((k + 1 : ℕ) + 1) ≤ 1 / (k + 1) := by
        apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
      exact this.trans h'
    have hne : ∀ k, (F k).Nonempty := fun k => by
      obtain ⟨a₁, b₁, n₁, a₂, b₂, n₂, h⟩ := h k
      exact ⟨_, h⟩
    have hbd : Bornology.IsBounded (F 0) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
      refine ⟨B, fun z hz => ?_⟩
      have := hB z fun i => by simpa [F] using hz i
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact this
    have hcpt : IsCompact (F 0) := Metric.isCompact_of_isClosed_isBounded (hcl 0) hbd
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hsub hne
      hcpt hcl
    refine ⟨y, fun i => ?_⟩
    have hk : ∀ k : ℕ, g i y ≤ 1 / (k + 1) := fun k => (mem_iInter.mp hy k) i
    by_contra hpos
    push Not at hpos
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hpos
    exact absurd (hk k) (not_le.mpr hk')

/-- The polygon of a pair of windows inside a square and the box. -/
def PolyR (C a₁ b₁ a₂ b₂ X₁ X₂ l₁ u₁ l₂ u₂ : ℝ) (t : ℝ) (y : ℝ × ℝ) : Prop :=
  y.1 - C ≤ t ∧ -C - y.1 ≤ t ∧ y.2 - C ≤ t ∧ -C - y.2 ≤ t ∧
  y.1 - b₁ ≤ t ∧ a₁ - y.1 ≤ t ∧ y.2 - b₂ ≤ t ∧ a₂ - y.2 ≤ t ∧
  y.1 * X₁ + y.2 - u₁ ≤ t ∧ l₁ - (y.1 * X₁ + y.2) ≤ t ∧
  y.1 * X₂ + y.2 - u₂ ≤ t ∧ l₂ - (y.1 * X₂ + y.2) ≤ t

/-- **Polygons through dyadic points.** -/
theorem polyR_nonempty_iff (C a₁ b₁ a₂ b₂ X₁ X₂ l₁ u₁ l₂ u₂ : ℝ) :
    (∃ y, PolyR C a₁ b₁ a₂ b₂ X₁ X₂ l₁ u₁ l₂ u₂ 0 y) ↔ ∀ k : ℕ, ∃ a b n a' b' n' : ℕ,
      PolyR C a₁ b₁ a₂ b₂ X₁ X₂ l₁ u₁ l₂ u₂ (1 / (k + 1)) (dyv a b n, dyv a' b' n') := by
  let g : Fin 12 → ℝ × ℝ → ℝ := ![fun y => y.1 - C, fun y => -C - y.1, fun y => y.2 - C,
    fun y => -C - y.2, fun y => y.1 - b₁, fun y => a₁ - y.1, fun y => y.2 - b₂,
    fun y => a₂ - y.2, fun y => y.1 * X₁ + y.2 - u₁, fun y => l₁ - (y.1 * X₁ + y.2),
    fun y => y.1 * X₂ + y.2 - u₂, fun y => l₂ - (y.1 * X₂ + y.2)]
  have hg : ∀ t y, (∀ i, g i y ≤ t) ↔ PolyR C a₁ b₁ a₂ b₂ X₁ X₂ l₁ u₁ l₂ u₂ t y := by
    intro t y
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, g, PolyR, Matrix.cons_val_zero,
      Matrix.cons_val_succ, and_true]
  have hcont : ∀ i, Continuous (g i) := by
    intro i
    fin_cases i <;> simp [g] <;> (try fun_prop)
  have := nonempty_iff_dyadic g hcont (|C| + 1) fun y hy => by
    have h := (hg 1 y).mp hy
    obtain ⟨h1, h2, h3, h4, -⟩ := h
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self C, neg_abs_le C]
  simp only [hg] at this
  exact this

end E1154.CTM
