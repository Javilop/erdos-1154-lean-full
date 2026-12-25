import E1154.CTM.CodedThin
import E1154.CTM.DyadicPoly

/-!
# The exceptional sets on codes (WP5)

`Exc ℓ L` is a finite union of closed dyadic squares: the marked squares of the survivors of the
sublists of `L` with fewer than `K` positions. Membership of a parameter `y` in it is described
here on codes (`excC_iff`), and the description is uniformly arithmetical (`arith_excC`), in:
* the cuts of `y` (oracles `2`, `3`);
* the line graph (oracle `4`);
* the cuts of the list `L` (oracles `7`, `8`: `Nat.pair i n` for `n` in the cut of the first,
  resp. second, coordinate of `L[i]`), and its length.

The marking condition counts the survivors `a` with `cell2 m Qd ∩ TwoHit j a ≠ ∅`. This
nonemptiness is decided by dyadic points through `nonempty_iff_dyadic`.

Search record: core `Tests.lean` (`testAt`, `two`, `TwoHit`, `meshPairs`, `sqBox`, `dm`, `Mark`,
`subs`, `surv`, `Exc`) is used as it is; the coded forms are new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## Tests at a fixed input, with cuts read from arbitrary sets -/

/-- The section of oracle `k` at `i`. -/
def sec (O : Oracle) (k i : ℕ) : Set ℕ := {n | Nat.pair i n ∈ O k}

/-- The dyadic number `d` is above the real with cut `S`. -/
def aboveS (S : Set ℕ) (d : ℕ × ℕ × ℕ) : Prop :=
  ∃ d' : ℕ × ℕ × ℕ, dltC d'.1 d'.2.1 d'.2.2 d.1 d.2.1 d.2.2 ∧ dcode d' ∉ S

/-- Upper bound of a window, through the cuts `S₁`, `S₂`. -/
def upS (D : HitData) (S₁ S₂ : Set ℕ) (j n ia ib w : ℕ) : Prop :=
  ∀ d : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ), dcode d.1 ∈ S₁ → dcode d.2 ∈ S₂ →
    cmpLeT (d.1, d.2, w, D.prec j, wR D j n ia ib)

/-- Lower bound of a window, through the cuts `S₁`, `S₂`. -/
def lowS (D : HitData) (S₁ S₂ : Set ℕ) (j n ia ib w : ℕ) : Prop :=
  ∀ d : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ), aboveS S₁ d.1 → aboveS S₂ d.2 →
    cmpGeT (d.1, d.2, w, D.prec j, wL D j n ia ib)

/-- The test (2) at bucket `j` for the input `w / 2^prec j`. -/
def testS (D : HitData) (S₁ S₂ G : Set ℕ) (j w : ℕ) : Prop :=
  ∃ n, D.bs j ≤ n ∧ n < D.bs (j + 1) ∧ ∃ ia ib, Nat.pair n (Nat.pair ia ib) ∈ G ∧
    upS D S₁ S₂ j n ia ib w ∧ lowS D S₁ S₂ j n ia ib w

theorem aboveS_iff {S : Set ℕ} {y : ℝ} (hS : IsCutCode S y) (d : ℕ × ℕ × ℕ) :
    aboveS S d ↔ y < dyv d.1 d.2.1 d.2.2 := by
  rw [lt_dyv_iff hS]
  unfold aboveS dcode
  simp only [dltC_iff, Prod.exists]

theorem upS_iff (D : HitData) (hCd : 0 < D.Cd) {S₁ S₂ : Set ℕ} {y : ℝ × ℝ}
    (h₁ : IsCutCode S₁ y.1) (h₂ : IsCutCode S₂ y.2) (j n ia ib w : ℕ) :
    upS D S₁ S₂ j n ia ib w ↔ y.1 * ((w : ℝ) / 2 ^ D.prec j) + y.2 ≤
      (((ia : ℤ) - ib : ℤ) + 1) / 2 ^ n + ((D.Cn : ℝ) / D.Cd + 1) / 2 ^ D.bs j := by
  have hu : 0 < (wR D j n ia ib).2.2 := by unfold wR; positivity
  rw [upper_iff h₁ h₂ (by positivity), ← wR_val D hCd]
  unfold upS cmpLeT dcode
  simp only [Prod.forall, cmpLe_iff _ _ _ _ _ _ _ _ _ _ _ hu]

theorem lowS_iff (D : HitData) (hCd : 0 < D.Cd) {S₁ S₂ : Set ℕ} {y : ℝ × ℝ}
    (h₁ : IsCutCode S₁ y.1) (h₂ : IsCutCode S₂ y.2) (j n ia ib w : ℕ) :
    lowS D S₁ S₂ j n ia ib w ↔ (((ia : ℤ) - ib : ℤ) : ℝ) / 2 ^ n -
      ((D.Cn : ℝ) / D.Cd + 1) / 2 ^ D.bs j ≤ y.1 * ((w : ℝ) / 2 ^ D.prec j) + y.2 := by
  have hu : 0 < (wL D j n ia ib).2.2 := by unfold wL; positivity
  rw [lower_iff h₁ h₂ (by positivity), ← wL_val D hCd]
  unfold lowS cmpGeT
  simp only [Prod.forall, aboveS_iff h₁, aboveS_iff h₂, cmpGe_iff _ _ _ _ _ _ _ _ _ _ _ hu]

/-- **The test at a fixed input on codes.** -/
theorem testS_iff {I : Type} [LinearOrder I] (P : Setup I) {D : HitData} (hD : D.Agrees P)
    {S₁ S₂ G : Set ℕ} {y : ℝ × ℝ} (h₁ : IsCutCode S₁ y.1) (h₂ : IsCutCode S₂ y.2)
    (hG : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ G ↔ ((ia : ℤ) - ib) ∈ P.c n) (j w : ℕ) :
    testS D S₁ S₂ G j w ↔ P.testAt j y ((w : ℝ) / 2 ^ P.prec j) := by
  have hr : (0 : ℝ) ≤ (P.C + 1) / 2 ^ P.bs j := by
    rw [← hD.C]; have : (0 : ℝ) ≤ (D.Cn : ℝ) / D.Cd := by positivity
    positivity
  unfold testS Setup.testAt
  simp only [hD.bs]
  refine exists_congr fun n => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [upS_iff D hD.Cd h₁ h₂, lowS_iff D hD.Cd h₁ h₂, hG, hD.bs, hD.C, hD.prec]
  simp only [unionAt, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ia, ib, hk, h1, h2⟩
    obtain ⟨z, hz, hz'⟩ := (exists_cell1_iff hr).mpr ⟨h2, h1⟩
    exact ⟨z, ⟨_, hk, hz⟩, hz'⟩
  · rintro ⟨z, ⟨i, hi, hz⟩, hz'⟩
    obtain ⟨h2, h1⟩ := (exists_cell1_iff hr).mp ⟨z, hz, hz'⟩
    have e : ((i.toNat : ℤ) - ((-i).toNat : ℤ)) = i := Int.toNat_sub_toNat_neg i
    exact ⟨i.toNat, (-i).toNat, by rw [e]; exact hi, by rw [e]; exact h1, by rw [e]; exact h2⟩

/-! ## Polygons on codes -/

/-- The value `(u₁ - u₂) / u₃` of a triple. -/
noncomputable def tval (u : ℕ × ℕ × ℕ) : ℝ := ((u.1 : ℝ) - u.2.1) / u.2.2

/-- `tval u + 1/(k+1)`. -/
def relU (k : ℕ) (u : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((k + 1) * u.1 + u.2.2, (k + 1) * u.2.1, (k + 1) * u.2.2)

/-- `tval u - 1/(k+1)`. -/
def relL (k : ℕ) (u : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((k + 1) * u.1, (k + 1) * u.2.1 + u.2.2, (k + 1) * u.2.2)

theorem relU_val (k : ℕ) {u : ℕ × ℕ × ℕ} (hu : 0 < u.2.2) :
    tval (relU k u) = tval u + 1 / (k + 1) := by
  have h : (0 : ℝ) < u.2.2 := by exact_mod_cast hu
  unfold tval relU
  push_cast
  field_simp
  ring

theorem relL_val (k : ℕ) {u : ℕ × ℕ × ℕ} (hu : 0 < u.2.2) :
    tval (relL k u) = tval u - 1 / (k + 1) := by
  have h : (0 : ℝ) < u.2.2 := by exact_mod_cast hu
  unfold tval relL
  push_cast
  field_simp
  ring

theorem relU_pos (k : ℕ) {u : ℕ × ℕ × ℕ} (hu : 0 < u.2.2) : 0 < (relU k u).2.2 := by
  unfold relU; positivity

theorem relL_pos (k : ℕ) {u : ℕ × ℕ × ℕ} (hu : 0 < u.2.2) : 0 < (relL k u).2.2 := by
  unfold relL; positivity

theorem cmpLeT_iff (d₁ d₂ : ℕ × ℕ × ℕ) (w p : ℕ) {u : ℕ × ℕ × ℕ} (hu : 0 < u.2.2) :
    cmpLeT (d₁, d₂, w, p, u) ↔
      dyv d₁.1 d₁.2.1 d₁.2.2 * ((w : ℝ) / 2 ^ p) + dyv d₂.1 d₂.2.1 d₂.2.2 ≤ tval u :=
  cmpLe_iff _ _ _ _ _ _ _ _ _ _ _ hu

theorem cmpGeT_iff (d₁ d₂ : ℕ × ℕ × ℕ) (w p : ℕ) {u : ℕ × ℕ × ℕ} (hu : 0 < u.2.2) :
    cmpGeT (d₁, d₂, w, p, u) ↔
      tval u ≤ dyv d₁.1 d₁.2.1 d₁.2.2 * ((w : ℝ) / 2 ^ p) + dyv d₂.1 d₂.2.1 d₂.2.2 :=
  cmpGe_iff _ _ _ _ _ _ _ _ _ _ _ hu

theorem dyv_zero : dyv 0 0 0 = 0 := by simp [dyv]

/-- The relaxed polygon of a pair `a` at bucket `j`, square `(qa₁ - qb₁, qa₂ - qb₂)`, windows
`v₁ = (n₁, ia₁, ib₁)` and `v₂`, on dyadic points `d₁`, `d₂`. -/
def PolyC (D : HitData) (j : ℕ) (q : ℕ × ℕ × ℕ × ℕ) (a : ℕ × ℕ) (v₁ v₂ : ℕ × ℕ × ℕ) (k : ℕ)
    (d₁ d₂ : ℕ × ℕ × ℕ) : Prop :=
  cmpLeT ((0, 0, 0), d₁, 0, 0, relU k (D.Cn, 0, D.Cd)) ∧
  cmpGeT ((0, 0, 0), d₁, 0, 0, relL k (0, D.Cn, D.Cd)) ∧
  cmpLeT ((0, 0, 0), d₂, 0, 0, relU k (D.Cn, 0, D.Cd)) ∧
  cmpGeT ((0, 0, 0), d₂, 0, 0, relL k (0, D.Cn, D.Cd)) ∧
  cmpLeT ((0, 0, 0), d₁, 0, 0, relU k (q.1 + 1, q.2.1, 2 ^ D.bs j)) ∧
  cmpGeT ((0, 0, 0), d₁, 0, 0, relL k (q.1, q.2.1, 2 ^ D.bs j)) ∧
  cmpLeT ((0, 0, 0), d₂, 0, 0, relU k (q.2.2.1 + 1, q.2.2.2, 2 ^ D.bs j)) ∧
  cmpGeT ((0, 0, 0), d₂, 0, 0, relL k (q.2.2.1, q.2.2.2, 2 ^ D.bs j)) ∧
  cmpLeT (d₁, d₂, a.1, D.prec j, relU k (wR D j v₁.1 v₁.2.1 v₁.2.2)) ∧
  cmpGeT (d₁, d₂, a.1, D.prec j, relL k (wL D j v₁.1 v₁.2.1 v₁.2.2)) ∧
  cmpLeT (d₁, d₂, a.2, D.prec j, relU k (wR D j v₂.1 v₂.2.1 v₂.2.2)) ∧
  cmpGeT (d₁, d₂, a.2, D.prec j, relL k (wL D j v₂.1 v₂.2.1 v₂.2.2))

theorem polyC_iff (D : HitData) (hCd : 0 < D.Cd) (j : ℕ) (q : ℕ × ℕ × ℕ × ℕ) (a : ℕ × ℕ)
    (v₁ v₂ : ℕ × ℕ × ℕ) (k : ℕ) (d₁ d₂ : ℕ × ℕ × ℕ) :
    PolyC D j q a v₁ v₂ k d₁ d₂ ↔ PolyR (tval (D.Cn, 0, D.Cd)) (tval (q.1, q.2.1, 2 ^ D.bs j))
      (tval (q.1 + 1, q.2.1, 2 ^ D.bs j)) (tval (q.2.2.1, q.2.2.2, 2 ^ D.bs j))
      (tval (q.2.2.1 + 1, q.2.2.2, 2 ^ D.bs j)) ((a.1 : ℝ) / 2 ^ D.prec j)
      ((a.2 : ℝ) / 2 ^ D.prec j) (tval (wL D j v₁.1 v₁.2.1 v₁.2.2))
      (tval (wR D j v₁.1 v₁.2.1 v₁.2.2)) (tval (wL D j v₂.1 v₂.2.1 v₂.2.2))
      (tval (wR D j v₂.1 v₂.2.1 v₂.2.2)) (1 / (k + 1))
      (dyv d₁.1 d₁.2.1 d₁.2.2, dyv d₂.1 d₂.2.1 d₂.2.2) := by
  have hC : 0 < (D.Cn, 0, D.Cd).2.2 := hCd
  have hC' : 0 < (0, D.Cn, D.Cd).2.2 := hCd
  have hm : ∀ x y : ℕ, 0 < (x, y, 2 ^ D.bs j).2.2 := fun _ _ => by positivity
  have hR : ∀ v : ℕ × ℕ × ℕ, 0 < (wR D j v.1 v.2.1 v.2.2).2.2 := fun _ => by unfold wR; positivity
  have hL : ∀ v : ℕ × ℕ × ℕ, 0 < (wL D j v.1 v.2.1 v.2.2).2.2 := fun _ => by unfold wL; positivity
  have hneg : tval (0, D.Cn, D.Cd) = -tval (D.Cn, 0, D.Cd) := by unfold tval; push_cast; ring
  unfold PolyC PolyR
  simp only [cmpLeT_iff _ _ _ _ (relU_pos k hC), cmpGeT_iff _ _ _ _ (relL_pos k hC'),
    cmpLeT_iff _ _ _ _ (relU_pos k (hm _ _)), cmpGeT_iff _ _ _ _ (relL_pos k (hm _ _)),
    cmpLeT_iff _ _ _ _ (relU_pos k (hR _)), cmpGeT_iff _ _ _ _ (relL_pos k (hL _)),
    relU_val k hC, relL_val k hC', relU_val k (hm _ _), relL_val k (hm _ _), relU_val k (hR _),
    relL_val k (hL _), hneg, dyv_zero, zero_mul, zero_add, Nat.cast_zero, zero_div]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h.1,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2]

theorem polyR_zero_iff (C a₁ b₁ a₂ b₂ X₁ X₂ l₁ u₁ l₂ u₂ : ℝ) (y : ℝ × ℝ) :
    PolyR C a₁ b₁ a₂ b₂ X₁ X₂ l₁ u₁ l₂ u₂ 0 y ↔ (y ∈ box C ∧ (y.1 ∈ Set.Icc a₁ b₁ ∧
      y.2 ∈ Set.Icc a₂ b₂)) ∧ (l₁ ≤ y.1 * X₁ + y.2 ∧ y.1 * X₁ + y.2 ≤ u₁) ∧
      (l₂ ≤ y.1 * X₂ + y.2 ∧ y.1 * X₂ + y.2 ≤ u₂) := by
  simp only [PolyR, sub_nonpos, box, Set.mem_prod, Set.mem_Icc]
  tauto

/-- The square `cell2 (bs j) Qd` meets `TwoHit j a`, on codes. -/
def neC (D : HitData) (O : Oracle) (j : ℕ) (q : ℕ × ℕ × ℕ × ℕ) (a : ℕ × ℕ) : Prop :=
  ∃ v₁ v₂ : ℕ × ℕ × ℕ, (D.bs j ≤ v₁.1 ∧ v₁.1 < D.bs (j + 1) ∧
    Nat.pair v₁.1 (Nat.pair v₁.2.1 v₁.2.2) ∈ O 4) ∧ (D.bs j ≤ v₂.1 ∧ v₂.1 < D.bs (j + 1) ∧
    Nat.pair v₂.1 (Nat.pair v₂.2.1 v₂.2.2) ∈ O 4) ∧
    ∀ k, ∃ d₁ d₂ : ℕ × ℕ × ℕ, PolyC D j q a v₁ v₂ k d₁ d₂

/-- The window of a test at a fixed input, as an existential over codes of cells. -/
theorem testAt_iff_codes {I : Type} [LinearOrder I] (P : Setup I) {D : HitData}
    (hD : D.Agrees P) {O : Oracle}
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (j : ℕ) (y : ℝ × ℝ) (X : ℝ) :
    P.testAt j y X ↔ ∃ v : ℕ × ℕ × ℕ, (D.bs j ≤ v.1 ∧ v.1 < D.bs (j + 1) ∧
      Nat.pair v.1 (Nat.pair v.2.1 v.2.2) ∈ O 4) ∧
      (tval (wL D j v.1 v.2.1 v.2.2) ≤ y.1 * X + y.2 ∧
        y.1 * X + y.2 ≤ tval (wR D j v.1 v.2.1 v.2.2)) := by
  have hr : (0 : ℝ) ≤ (P.C + 1) / 2 ^ P.bs j := by
    rw [← hD.C]; have : (0 : ℝ) ≤ (D.Cn : ℝ) / D.Cd := by positivity
    positivity
  have eR : ∀ n ia ib, tval (wR D j n ia ib) =
      (((ia : ℤ) - ib : ℤ) + 1) / 2 ^ n + (P.C + 1) / 2 ^ P.bs j := fun n ia ib => by
    rw [tval, wR_val D hD.Cd, hD.C, hD.bs]
  have eL : ∀ n ia ib, tval (wL D j n ia ib) =
      (((ia : ℤ) - ib : ℤ) : ℝ) / 2 ^ n - (P.C + 1) / 2 ^ P.bs j := fun n ia ib => by
    rw [tval, wL_val D hD.Cd, hD.C, hD.bs]
  unfold Setup.testAt
  simp only [unionAt, Set.mem_iUnion, exists_prop, Prod.exists, eR, eL, hO4, hD.bs]
  constructor
  · rintro ⟨n, h1, h2, z, ⟨i, hi, hz⟩, hz'⟩
    obtain ⟨h3, h4⟩ := (exists_cell1_iff hr).mp ⟨z, hz, hz'⟩
    have e : ((i.toNat : ℤ) - ((-i).toNat : ℤ)) = i := Int.toNat_sub_toNat_neg i
    exact ⟨n, i.toNat, (-i).toNat, ⟨h1, h2, by rw [e]; exact hi⟩, by rw [e]; exact h3,
      by rw [e]; exact h4⟩
  · rintro ⟨n, ia, ib, ⟨h1, h2, hk⟩, h3, h4⟩
    obtain ⟨z, hz, hz'⟩ := (exists_cell1_iff hr).mpr ⟨h3, h4⟩
    exact ⟨n, h1, h2, z, ⟨_, hk, hz⟩, hz'⟩

/-- **Nonemptiness of `cell2 ∩ TwoHit` on codes.** -/
theorem neC_iff {I : Type} [LinearOrder I] (P : Setup I) {D : HitData} (hD : D.Agrees P)
    {O : Oracle} (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (j : ℕ) (q : ℕ × ℕ × ℕ × ℕ) (a : ℕ × ℕ) :
    neC D O j q a ↔ (cell2 (P.bs j) ((q.1 : ℤ) - q.2.1, (q.2.2.1 : ℤ) - q.2.2.2) ∩
      P.TwoHit j a).Nonempty := by
  have hCv : tval (D.Cn, 0, D.Cd) = P.C := by rw [← hD.C]; simp [tval]
  have hc : ∀ x y : ℕ, tval (x, y, 2 ^ D.bs j) = (((x : ℤ) - y : ℤ) : ℝ) / 2 ^ P.bs j := by
    intro x y; simp [tval, hD.bs]
  have hc' : ∀ x y : ℕ, tval (x + 1, y, 2 ^ D.bs j) = ((((x : ℤ) - y : ℤ) : ℝ) + 1) / 2 ^ P.bs j := by
    intro x y; simp [tval, hD.bs]; ring
  unfold neC
  simp only [Set.Nonempty, Set.mem_inter_iff, Setup.TwoHit, Set.mem_setOf_eq, Setup.two]
  have hX : ∀ w : ℕ, (w : ℝ) / 2 ^ D.prec j = (w : ℝ) / 2 ^ P.prec j := fun w => by rw [hD.prec]
  simp only [testAt_iff_codes P hD hO4]
  constructor
  · rintro ⟨v₁, v₂, h1, h2, h⟩
    have hk : ∀ k : ℕ, ∃ e₁ f₁ g₁ e₂ f₂ g₂ : ℕ, PolyR (tval (D.Cn, 0, D.Cd))
        (tval (q.1, q.2.1, 2 ^ D.bs j)) (tval (q.1 + 1, q.2.1, 2 ^ D.bs j))
        (tval (q.2.2.1, q.2.2.2, 2 ^ D.bs j)) (tval (q.2.2.1 + 1, q.2.2.2, 2 ^ D.bs j))
        ((a.1 : ℝ) / 2 ^ D.prec j) ((a.2 : ℝ) / 2 ^ D.prec j) (tval (wL D j v₁.1 v₁.2.1 v₁.2.2))
        (tval (wR D j v₁.1 v₁.2.1 v₁.2.2)) (tval (wL D j v₂.1 v₂.2.1 v₂.2.2))
        (tval (wR D j v₂.1 v₂.2.1 v₂.2.2)) (1 / (k + 1)) (dyv e₁ f₁ g₁, dyv e₂ f₂ g₂) := by
      intro k
      obtain ⟨d₁, d₂, hd⟩ := h k
      exact ⟨_, _, _, _, _, _, (polyC_iff D hD.Cd j q a v₁ v₂ k d₁ d₂).mp hd⟩
    obtain ⟨y, hy⟩ := (polyR_nonempty_iff _ _ _ _ _ _ _ _ _ _ _).mpr hk
    rw [polyR_zero_iff, hCv, hc, hc', hc, hc', hX, hX] at hy
    obtain ⟨⟨hbox, hy1, hy2⟩, hw1, hw2⟩ := hy
    exact ⟨y, ⟨hy1, hy2⟩, hbox, ⟨v₁, h1, hw1⟩, ⟨v₂, h2, hw2⟩⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, hbox, ⟨v₁, h1, hw1⟩, ⟨v₂, h2, hw2⟩⟩
    refine ⟨v₁, v₂, h1, h2, fun k => ?_⟩
    have hy : PolyR (tval (D.Cn, 0, D.Cd))
        (tval (q.1, q.2.1, 2 ^ D.bs j)) (tval (q.1 + 1, q.2.1, 2 ^ D.bs j))
        (tval (q.2.2.1, q.2.2.2, 2 ^ D.bs j)) (tval (q.2.2.1 + 1, q.2.2.2, 2 ^ D.bs j))
        ((a.1 : ℝ) / 2 ^ D.prec j) ((a.2 : ℝ) / 2 ^ D.prec j) (tval (wL D j v₁.1 v₁.2.1 v₁.2.2))
        (tval (wR D j v₁.1 v₁.2.1 v₁.2.2)) (tval (wL D j v₂.1 v₂.2.1 v₂.2.2))
        (tval (wR D j v₂.1 v₂.2.1 v₂.2.2)) 0 y := by
      rw [polyR_zero_iff, hCv, hc, hc', hc, hc', hX, hX]
      exact ⟨⟨hbox, hy1, hy2⟩, hw1, hw2⟩
    obtain ⟨a₁, b₁, n₁, a₂, b₂, n₂, hd⟩ := (polyR_nonempty_iff _ _ _ _ _ _ _ _ _ _ _).mp ⟨y, hy⟩ k
    exact ⟨(a₁, b₁, n₁), (a₂, b₂, n₂), (polyC_iff D hD.Cd j q a v₁ v₂ k _ _).mpr hd⟩

/-! ## Numeric data of the exceptional sets -/

/-- Numeric data of the exceptional sets: the hit data, `K`, the mesh thresholds, the marking
thresholds `dm` and the sizes `⌈C 2^m⌉ + 1` of the boxes of squares. -/
structure ExcData extends HitData where
  K : ℕ
  thr : ℕ → ℕ
  dm : ℕ → ℕ
  sq : ℕ → ℕ

/-- The numeric data are primitive recursive. -/
structure ExcData.Prim (E : ExcData) : Prop where
  hit : E.toHitData.Prim
  thr : Primrec E.thr
  dm : Primrec E.dm
  sq : Primrec E.sq

/-- The numeric data of a setup. -/
structure ExcData.Agrees {I : Type} [LinearOrder I] (E : ExcData) (P : Setup I) : Prop where
  hit : E.toHitData.Agrees P
  K : E.K = P.K
  thr : ∀ j k : ℕ, (2 : ℝ) ^ (-(P.eps * P.bs j)) / 2 ≤ (k : ℝ) / 2 ^ P.prec j ↔ E.thr j ≤ k
  dm : ∀ m, E.dm m = P.dm m
  sq : ∀ m, (E.sq m : ℤ) = ⌈P.C * 2 ^ m⌉ + 1

/-! ## Survivors and marks -/

/-- Mesh pairs on codes. -/
def meshC (E : ExcData) (j : ℕ) (a : ℕ × ℕ) : Prop :=
  a.1 ≤ 2 ^ E.prec j ∧ a.2 ≤ 2 ^ E.prec j ∧ E.thr j ≤ (a.1 - a.2) + (a.2 - a.1)

theorem abs_natCast_sub (m n : ℕ) : |(m : ℝ) - n| = (((m - n) + (n - m) : ℕ) : ℝ) := by
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (by simp [h])]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by simp [h])]

theorem meshC_iff {I : Type} [LinearOrder I] {P : Setup I} {E : ExcData} (hE : E.Agrees P)
    (j : ℕ) (a : ℕ × ℕ) : meshC E j a ↔ a ∈ P.meshPairs j := by
  unfold meshC Setup.meshPairs
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, abs_natCast_sub,
    hE.thr, hE.hit.prec]
  omega

/-- Both inputs of the pair pass the test for the `i`-th parameter of the list. -/
def twoS (E : ExcData) (O : Oracle) (i j : ℕ) (a : ℕ × ℕ) : Prop :=
  testS E.toHitData (sec O 7 i) (sec O 8 i) (O 4) j a.1 ∧
    testS E.toHitData (sec O 7 i) (sec O 8 i) (O 4) j a.2

/-- Survivors on codes; `t` codes the set of positions. -/
def survC (E : ExcData) (O : Oracle) (j t : ℕ) (a : ℕ × ℕ) : Prop :=
  meshC E j a ∧ ∀ i, i ∈ fdec t → twoS E O i j a

section Lists

variable {I : Type} [LinearOrder I] (P : Setup I) {E : ExcData} (hE : E.Agrees P)
  {O : Oracle} (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
  (L : List (ℝ × ℝ))
  (hL : ∀ i < L.length, IsCutCode (sec O 7 i) (L.getD i 0).1 ∧ IsCutCode (sec O 8 i) (L.getD i 0).2)
include hE hO4 hL

theorem survC_iff (j t : ℕ) (ht : ∀ i, i ∈ fdec t → i < L.length) (a : ℕ × ℕ) :
    survC E O j t a ↔ a ∈ P.surv j L (fdec t) := by
  unfold survC Setup.surv twoS
  simp only [Finset.mem_filter]
  rw [meshC_iff hE]
  refine and_congr Iff.rfl (forall_congr' fun i => imp_congr_right fun hi => ?_)
  obtain ⟨h7, h8⟩ := hL i (ht i hi)
  rw [testS_iff P hE.hit h7 h8 hO4, testS_iff P hE.hit h7 h8 hO4]
  rfl

end Lists

/-- `S` is the strictly increasing list of the numbers satisfying `p`. -/
def SetL (p : ℕ → Prop) (S : List ℕ) : Prop := SortedIdx (· < ·) S ∧ ∀ c, c ∈ S ↔ p c

theorem setL_length {p : ℕ → Prop} {S : List ℕ} (h : SetL p S) (F : Finset (ℕ × ℕ))
    (hF : ∀ c, p c ↔ Nat.unpair c ∈ F) : S.length = F.card := by
  obtain ⟨hs, hm⟩ := h
  rw [sortedIdx_iff] at hs
  have hnd : S.Nodup := hs.imp (fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  have : S.toFinset = F.image fun a => Nat.pair a.1 a.2 := by
    ext c
    rw [List.mem_toFinset, hm, hF, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, Nat.pair_unpair c⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  rw [this, Finset.card_image_of_injective]
  intro a b h
  have := congrArg Nat.unpair h
  simpa using this

theorem exists_setL (F : Finset (ℕ × ℕ)) :
    ∃ S, SetL (fun c => Nat.unpair c ∈ F) S := by
  classical
  set G := F.image fun a => Nat.pair a.1 a.2
  refine ⟨G.sort (· ≤ ·), ?_, fun c => ?_⟩
  · rw [sortedIdx_iff]
    exact ((Finset.pairwise_sort G (· ≤ ·)).and (Finset.sort_nodup G (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  · rw [Finset.mem_sort, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨_, h, Nat.pair_unpair c⟩

/-- Marked squares on codes: `q` codes the square `(q₁ - q₂, q₃ - q₄)`. -/
def MarkC (E : ExcData) (O : Oracle) (j t : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (q.2.1 ≤ q.1 + E.sq (E.bs j) ∧ q.1 ≤ q.2.1 + E.sq (E.bs j) ∧
    q.2.2.2 ≤ q.2.2.1 + E.sq (E.bs j) ∧ q.2.2.1 ≤ q.2.2.2 + E.sq (E.bs j)) ∧
  ∃ S S', SetL (fun c => survC E O j t (Nat.unpair c)) S ∧
    SetL (fun c => c ∈ S ∧ neC E.toHitData O j q (Nat.unpair c)) S' ∧
    0 < S.length ∧ S.length ≤ E.dm (E.bs j) * S'.length

theorem sqBox_iff {I : Type} [LinearOrder I] {P : Setup I} {E : ExcData} (hE : E.Agrees P)
    (j : ℕ) (q : ℕ × ℕ × ℕ × ℕ) :
    ((q.1 : ℤ) - q.2.1, (q.2.2.1 : ℤ) - q.2.2.2) ∈ P.sqBox (P.bs j) ↔
      (q.2.1 ≤ q.1 + E.sq (E.bs j) ∧ q.1 ≤ q.2.1 + E.sq (E.bs j) ∧
        q.2.2.2 ≤ q.2.2.1 + E.sq (E.bs j) ∧ q.2.2.1 ≤ q.2.2.2 + E.sq (E.bs j)) := by
  unfold Setup.sqBox
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, ← hE.sq, hE.hit.bs]
  simp only
  omega

theorem markC_iff {I : Type} [LinearOrder I] (P : Setup I) {E : ExcData} (hE : E.Agrees P)
    {O : Oracle} (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (L : List (ℝ × ℝ))
    (hL : ∀ i < L.length, IsCutCode (sec O 7 i) (L.getD i 0).1 ∧ IsCutCode (sec O 8 i) (L.getD i 0).2)
    (j t : ℕ) (ht : ∀ i, i ∈ fdec t → i < L.length) (q : ℕ × ℕ × ℕ × ℕ) :
    MarkC E O j t q ↔
      ((q.1 : ℤ) - q.2.1, (q.2.2.1 : ℤ) - q.2.2.2) ∈ P.Mark j (P.surv j L (fdec t)) := by
  classical
  have hs := survC_iff P hE hO4 L hL j t ht
  set I0 := P.surv j L (fdec t)
  set I1 := I0.filter fun a => (cell2 (P.bs j) ((q.1 : ℤ) - q.2.1, (q.2.2.1 : ℤ) - q.2.2.2) ∩
    P.TwoHit j a).Nonempty
  have hlen : ∀ S, SetL (fun c => survC E O j t (Nat.unpair c)) S → S.length = I0.card :=
    fun S h => setL_length h I0 fun c => hs _
  have hlen' : ∀ S S', SetL (fun c => survC E O j t (Nat.unpair c)) S →
      SetL (fun c => c ∈ S ∧ neC E.toHitData O j q (Nat.unpair c)) S' → S'.length = I1.card := by
    intro S S' hS hS'
    refine setL_length hS' I1 fun c => ?_
    simp only [hS.2, I1, Finset.mem_filter, hs, neC_iff P hE.hit hO4]
  unfold MarkC Setup.Mark
  simp only [Finset.mem_filter]
  rw [sqBox_iff hE, hE.dm, hE.hit.bs]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨S, S', hS, hS', h1, h2⟩
    rw [hlen S hS] at h1 h2
    rw [hlen' S S' hS hS'] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨S, hS⟩ := exists_setL I0
    have hS0 : SetL (fun c => survC E O j t (Nat.unpair c)) S :=
      ⟨hS.1, fun c => by simp only [hS.2, hs]⟩
    obtain ⟨S', hS'⟩ := exists_setL I1
    have hS1 : SetL (fun c => c ∈ S ∧ neC E.toHitData O j q (Nat.unpair c)) S' :=
      ⟨hS'.1, fun c => by simp only [hS'.2, hS0.2, I1, Finset.mem_filter, hs, neC_iff P hE.hit hO4]⟩
    refine ⟨S, S', hS0, hS1, ?_, ?_⟩
    · rw [hlen S hS0]; exact h1
    · rw [hlen S hS0, hlen' S S' hS0 hS1]; exact h2

/-! ## Exceptional sets on codes -/

/-- The point with cuts `S₁`, `S₂` lies in the square `(q₁ - q₂, q₃ - q₄)` of level `m`. -/
def cellS (S₁ S₂ : Set ℕ) (m : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ¬ aboveS S₁ (q.1, q.2.1, m) ∧ dcode (q.1 + 1, q.2.1, m) ∉ S₁ ∧
  ¬ aboveS S₂ (q.2.2.1, q.2.2.2, m) ∧ dcode (q.2.2.1 + 1, q.2.2.2, m) ∉ S₂

theorem cellS_iff {S₁ S₂ : Set ℕ} {y : ℝ × ℝ} (h₁ : IsCutCode S₁ y.1) (h₂ : IsCutCode S₂ y.2)
    (m : ℕ) (q : ℕ × ℕ × ℕ × ℕ) :
    cellS S₁ S₂ m q ↔ y ∈ cell2 m ((q.1 : ℤ) - q.2.1, (q.2.2.1 : ℤ) - q.2.2.2) := by
  unfold cellS dcode
  rw [aboveS_iff h₁, aboveS_iff h₂, h₁, h₂]
  simp only [cell2, cell1, Set.mem_prod, Set.mem_Icc, dyv, not_lt]
  push_cast
  simp only [add_sub_right_comm, and_assoc]

/-- The exceptional set of group `ℓ` for a list of length `n`, on codes. -/
def excC (E : ExcData) (O : Oracle) (ℓ n : ℕ) : Prop :=
  ∃ j, grpC E.toHitData ℓ j ∧ ∃ t, (∀ i, i ∈ fdec t → i < n) ∧ (fdec t).card < E.K ∧
    ∃ q, MarkC E O j t q ∧ cellS (O 2) (O 3) (E.bs j) q

/-- **The exceptional sets on codes.** -/
theorem excC_iff {I : Type} [LinearOrder I] (P : Setup I) {E : ExcData} (hE : E.Agrees P)
    {O : Oracle} (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (L : List (ℝ × ℝ))
    (hL : ∀ i < L.length, IsCutCode (sec O 7 i) (L.getD i 0).1 ∧ IsCutCode (sec O 8 i) (L.getD i 0).2)
    {y : ℝ × ℝ} (h₂ : IsCutCode (O 2) y.1) (h₃ : IsCutCode (O 3) y.2) (ℓ : ℕ) :
    excC E O ℓ L.length ↔ y ∈ P.Exc ℓ L := by
  classical
  unfold excC Setup.Exc
  simp only [Set.mem_iUnion, exists_prop, grpC_iff hE.hit]
  refine exists_congr fun j => and_congr Iff.rfl ?_
  constructor
  · rintro ⟨t, ht, hK, q, hm, hc⟩
    refine ⟨fdec t, ?_, _, (markC_iff P hE hO4 L hL j t ht q).mp hm, ?_⟩
    · simp only [Setup.subs, Finset.mem_filter, Finset.mem_powerset, hE.K] at hK ⊢
      exact ⟨fun i hi => Finset.mem_range.mpr (ht i hi), hK⟩
    · rw [← hE.hit.bs]; exact (cellS_iff h₂ h₃ _ q).mp hc
  · rintro ⟨T, hT, Qd, hQ, hy⟩
    simp only [Setup.subs, Finset.mem_filter, Finset.mem_powerset] at hT
    have ht : ∀ i, i ∈ fdec (fcode T) → i < L.length := fun i hi => by
      rw [fdec_fcode] at hi; exact Finset.mem_range.mp (hT.1 hi)
    set q : ℕ × ℕ × ℕ × ℕ := (Qd.1.toNat, (-Qd.1).toNat, Qd.2.toNat, (-Qd.2).toNat)
    have hq : ((q.1 : ℤ) - q.2.1, (q.2.2.1 : ℤ) - q.2.2.2) = Qd := by
      simp only [q, Int.toNat_sub_toNat_neg]
    refine ⟨fcode T, ht, by rw [fdec_fcode, hE.K]; exact hT.2, q, ?_, ?_⟩
    · rw [markC_iff P hE hO4 L hL j _ ht q, hq, fdec_fcode]; exact hQ
    · rw [cellS_iff h₂ h₃, hq, hE.hit.bs]; exact hy

/-! ## Arithmeticity -/

theorem arith_cmpLeT {α : Type} [Primcodable α]
    {f : α → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ} (hf : Primrec f) :
    ArithOn fun _ x => cmpLeT (f x) :=
  ArithOn.prim (primrecPred_cmpLe.comp hf)

theorem arith_cmpGeT {α : Type} [Primcodable α]
    {f : α → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ} (hf : Primrec f) :
    ArithOn fun _ x => cmpGeT (f x) :=
  ArithOn.prim (primrecPred_cmpGe.comp hf)

theorem arith_aboveSec (k : ℕ) :
    ArithOn fun O (p : ℕ × ℕ × ℕ × ℕ) => aboveS (sec O k p.1) p.2 := by
  unfold aboveS sec
  have h : PrimrecPred fun q : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      dltC q.2.1 q.2.2.1 q.2.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 :=
    primrecPred_dltC.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact ArithOn.ex (ArithOn.and (ArithOn.prim h) (ArithOn.not (ArithOn.mem k
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (primrec_dcode.comp Primrec.snd)))))

theorem primrec_relU : Primrec fun p : ℕ × ℕ × ℕ × ℕ => relU p.1 p.2 := by
  unfold relU; arith

theorem primrec_relL : Primrec fun p : ℕ × ℕ × ℕ × ℕ => relL p.1 p.2 := by
  unfold relL; arith

section ArithHit

variable {D : HitData} (hD : D.Prim)
include hD

theorem arith_upSec : ArithOn fun O (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    upS D (sec O 7 q.1) (sec O 8 q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have hpr := hD.prec
  have hR := primrec_wR hD
  unfold upS sec
  refine ArithOn.all (ArithOn.imp (ArithOn.mem 7 (Primrec₂.natPair.comp
    (Primrec.fst.comp Primrec.fst) (primrec_dcode.comp (Primrec.fst.comp Primrec.snd))))
    (ArithOn.imp (ArithOn.mem 8 (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
    (primrec_dcode.comp (Primrec.snd.comp Primrec.snd)))) (arith_cmpLeT ?_)))
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.snd.comp Primrec.snd)
    (Primrec.pair ?_ (Primrec.pair ?_ ?_)))
  · arith
  · arith [hpr]
  · exact hR.comp (Primrec.pair (by arith) (Primrec.pair (by arith) (Primrec.pair (by arith)
      (by arith))))

theorem arith_lowSec : ArithOn fun O (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    lowS D (sec O 7 q.1) (sec O 8 q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have hpr := hD.prec
  have hL := primrec_wL hD
  unfold lowS
  refine ArithOn.all (ArithOn.imp ((arith_aboveSec 7).comp (Primrec.pair
    (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
    (ArithOn.imp ((arith_aboveSec 8).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd))) (arith_cmpGeT ?_)))
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.snd.comp Primrec.snd)
    (Primrec.pair ?_ (Primrec.pair ?_ ?_)))
  · arith
  · arith [hpr]
  · exact hL.comp (Primrec.pair (by arith) (Primrec.pair (by arith) (Primrec.pair (by arith)
      (by arith))))

theorem arith_testSec : ArithOn fun O (q : ℕ × ℕ × ℕ) =>
    testS D (sec O 7 q.1) (sec O 8 q.1) (O 4) q.2.1 q.2.2 := by
  have hbs := hD.bs
  have hup := arith_upSec hD
  have hlow := arith_lowSec hD
  have hu : ∀ {α : Type} [Primcodable α] {f₀ f₁ f₂ f₃ f₄ f₅ : α → ℕ}, Primrec f₀ → Primrec f₁ →
      Primrec f₂ → Primrec f₃ → Primrec f₄ → Primrec f₅ → ArithOn fun O x =>
        upS D (sec O 7 (f₀ x)) (sec O 8 (f₀ x)) (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x) :=
    fun h0 h1 h2 h3 h4 h5 => hup.comp (Primrec.pair h0 (Primrec.pair h1 (Primrec.pair h2
      (Primrec.pair h3 (Primrec.pair h4 h5)))))
  have hl : ∀ {α : Type} [Primcodable α] {f₀ f₁ f₂ f₃ f₄ f₅ : α → ℕ}, Primrec f₀ → Primrec f₁ →
      Primrec f₂ → Primrec f₃ → Primrec f₄ → Primrec f₅ → ArithOn fun O x =>
        lowS D (sec O 7 (f₀ x)) (sec O 8 (f₀ x)) (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x) :=
    fun h0 h1 h2 h3 h4 h5 => hlow.comp (Primrec.pair h0 (Primrec.pair h1 (Primrec.pair h2
      (Primrec.pair h3 (Primrec.pair h4 h5)))))
  unfold testS
  refine ArithOn.ex (ArithOn.and (ArithOn.le ?_ ?_) (ArithOn.and (ArithOn.lt ?_ ?_)
    (ArithOn.ex (ArithOn.ex (ArithOn.and (ArithOn.mem 4 ?_) (ArithOn.and
    (hu ?_ ?_ ?_ ?_ ?_ ?_) (hl ?_ ?_ ?_ ?_ ?_ ?_)))))))
  all_goals arith [hbs]

theorem arith_polyC {α : Type} [Primcodable α] {j : α → ℕ} {q : α → ℕ × ℕ × ℕ × ℕ}
    {a : α → ℕ × ℕ} {v₁ v₂ : α → ℕ × ℕ × ℕ} {k : α → ℕ} {d₁ d₂ : α → ℕ × ℕ × ℕ}
    (hj : Primrec j) (hq : Primrec q) (ha : Primrec a) (hv₁ : Primrec v₁) (hv₂ : Primrec v₂)
    (hk : Primrec k) (hd₁ : Primrec d₁) (hd₂ : Primrec d₂) :
    ArithOn fun _ x => PolyC D (j x) (q x) (a x) (v₁ x) (v₂ x) (k x) (d₁ x) (d₂ x) := by
  have hbs := hD.bs
  have hpr := hD.prec
  have hR := primrec_wR hD
  have hL := primrec_wL hD
  have hU : ∀ {u : α → ℕ × ℕ × ℕ}, Primrec u → Primrec fun x => relU (k x) (u x) :=
    fun hu => primrec_relU.comp (Primrec.pair hk hu)
  have hW : ∀ {u : α → ℕ × ℕ × ℕ}, Primrec u → Primrec fun x => relL (k x) (u x) :=
    fun hu => primrec_relL.comp (Primrec.pair hk hu)
  have hm : Primrec fun x => 2 ^ D.bs (j x) := primrec_pow2' (hbs.comp hj)
  have hp : Primrec fun x => D.prec (j x) := hpr.comp hj
  have hwR : ∀ {v : α → ℕ × ℕ × ℕ}, Primrec v → Primrec fun x => wR D (j x) (v x).1 (v x).2.1 (v x).2.2 :=
    fun hv => hR.comp (Primrec.pair hj (Primrec.pair (Primrec.fst.comp hv)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hv)) (Primrec.snd.comp (Primrec.snd.comp hv)))))
  have hwL : ∀ {v : α → ℕ × ℕ × ℕ}, Primrec v → Primrec fun x => wL D (j x) (v x).1 (v x).2.1 (v x).2.2 :=
    fun hv => hL.comp (Primrec.pair hj (Primrec.pair (Primrec.fst.comp hv)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hv)) (Primrec.snd.comp (Primrec.snd.comp hv)))))
  have z3 : Primrec fun _ : α => ((0, 0, 0) : ℕ × ℕ × ℕ) := Primrec.const _
  have z : Primrec fun _ : α => (0 : ℕ) := Primrec.const _
  have q1 : Primrec fun x => (q x).1 := Primrec.fst.comp hq
  have q2 : Primrec fun x => (q x).2.1 := Primrec.fst.comp (Primrec.snd.comp hq)
  have q3 : Primrec fun x => (q x).2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hq))
  have q4 : Primrec fun x => (q x).2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq))
  have t3 : ∀ {f g h : α → ℕ}, Primrec f → Primrec g → Primrec h →
      Primrec fun x => (f x, g x, h x) := fun hf hg hh => Primrec.pair hf (Primrec.pair hg hh)
  have c5 : ∀ {e₁ e₂ : α → ℕ × ℕ × ℕ} {w p : α → ℕ} {u : α → ℕ × ℕ × ℕ}, Primrec e₁ →
      Primrec e₂ → Primrec w → Primrec p → Primrec u →
      Primrec fun x => (e₁ x, e₂ x, w x, p x, u x) := fun h1 h2 h3 h4 h5 =>
    Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3 (Primrec.pair h4 h5)))
  have cC : Primrec fun _ : α => ((D.Cn, 0, D.Cd) : ℕ × ℕ × ℕ) := Primrec.const _
  have cC' : Primrec fun _ : α => ((0, D.Cn, D.Cd) : ℕ × ℕ × ℕ) := Primrec.const _
  have a1 : Primrec fun x => (a x).1 := Primrec.fst.comp ha
  have a2 : Primrec fun x => (a x).2 := Primrec.snd.comp ha
  unfold PolyC
  refine ArithOn.and (arith_cmpLeT (c5 z3 hd₁ z z (hU cC))) (ArithOn.and
    (arith_cmpGeT (c5 z3 hd₁ z z (hW cC'))) (ArithOn.and (arith_cmpLeT (c5 z3 hd₂ z z (hU cC)))
    (ArithOn.and (arith_cmpGeT (c5 z3 hd₂ z z (hW cC'))) (ArithOn.and
    (arith_cmpLeT (c5 z3 hd₁ z z (hU (t3 (Primrec.succ.comp q1) q2 hm)))) (ArithOn.and
    (arith_cmpGeT (c5 z3 hd₁ z z (hW (t3 q1 q2 hm)))) (ArithOn.and
    (arith_cmpLeT (c5 z3 hd₂ z z (hU (t3 (Primrec.succ.comp q3) q4 hm)))) (ArithOn.and
    (arith_cmpGeT (c5 z3 hd₂ z z (hW (t3 q3 q4 hm)))) (ArithOn.and
    (arith_cmpLeT (c5 hd₁ hd₂ a1 hp (hU (hwR hv₁)))) (ArithOn.and
    (arith_cmpGeT (c5 hd₁ hd₂ a1 hp (hW (hwL hv₁)))) (ArithOn.and
    (arith_cmpLeT (c5 hd₁ hd₂ a2 hp (hU (hwR hv₂))))
    (arith_cmpGeT (c5 hd₁ hd₂ a2 hp (hW (hwL hv₂))))))))))))))

theorem arith_neC : ArithOn fun O (x : ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) =>
    neC D O x.1 x.2.1 x.2.2 := by
  have hbs := hD.bs
  have hv : ∀ {α : Type} [Primcodable α] {j : α → ℕ} {v : α → ℕ × ℕ × ℕ}, Primrec j → Primrec v →
      ArithOn fun O x => D.bs (j x) ≤ (v x).1 ∧ (v x).1 < D.bs (j x + 1) ∧
        Nat.pair (v x).1 (Nat.pair (v x).2.1 (v x).2.2) ∈ O 4 := fun hj hv' =>
    ArithOn.and (ArithOn.le (hbs.comp hj) (Primrec.fst.comp hv')) (ArithOn.and
      (ArithOn.lt (Primrec.fst.comp hv') (hbs.comp (Primrec.succ.comp hj))) (ArithOn.mem 4
      (Primrec₂.natPair.comp (Primrec.fst.comp hv') (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.snd.comp hv')) (Primrec.snd.comp (Primrec.snd.comp hv'))))))
  unfold neC
  refine ArithOn.ex (ArithOn.ex (ArithOn.and (hv ?_ ?_) (ArithOn.and (hv ?_ ?_)
    (ArithOn.all (ArithOn.ex (ArithOn.ex (arith_polyC hD ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)))))))
  all_goals arith

end ArithHit

theorem arith_setL {α : Type} [Primcodable α] {p : Oracle → α → ℕ → Prop}
    (h : ArithOn fun O (q : α × ℕ) => p O q.1 q.2) :
    ArithOn fun O (q : α × List ℕ) => SetL (p O q.1) q.2 := by
  unfold SetL
  have hs := arith_sortedIdx (α := α) (lt := fun _ _ u v => u < v)
    (ArithOn.lt (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine ArithOn.and hs (ArithOn.all (ArithOn.iff (ArithOn.listMem Primrec.snd
    (Primrec.snd.comp Primrec.fst)) (h.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    Primrec.snd))))

section ArithExc

variable {E : ExcData} (hE : E.Prim)
include hE

theorem arith_survC : ArithOn fun O (q : ℕ × ℕ × (ℕ × ℕ)) => survC E O q.1 q.2.1 q.2.2 := by
  have hpr := hE.hit.prec
  have hthr := hE.thr
  have ht := arith_testSec hE.hit
  unfold survC meshC twoS
  refine ArithOn.and ?_ (ArithOn.all (ArithOn.imp (ArithOn.fmem Primrec.snd (by arith))
    (ArithOn.and (ht.comp (Primrec.pair Primrec.snd (Primrec.pair
      (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
    (ht.comp (Primrec.pair Primrec.snd (Primrec.pair
      (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))))
  arith [hpr, hthr, primrec_pow2']

theorem arith_markC : ArithOn fun O (x : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ)) =>
    MarkC E O x.1 x.2.1 x.2.2 := by
  have hbs := hE.hit.bs
  have hsq := hE.sq
  have hdm := hE.dm
  have hs := arith_survC hE
  have hn := arith_neC hE.hit
  have h1 : ArithOn fun O (q : (ℕ × ℕ) × ℕ) => survC E O q.1.1 q.1.2 (Nat.unpair q.2) :=
    hs.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
      (Primrec.snd.comp Primrec.fst) (Primrec.unpair.comp Primrec.snd)))
  have h2 : ArithOn fun O (q : (ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) × ℕ) =>
      q.2 ∈ q.1.2.2 ∧ neC E.toHitData O q.1.1 q.1.2.1 (Nat.unpair q.2) :=
    ArithOn.and (ArithOn.listMem Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (hn.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.unpair.comp Primrec.snd))))
  have hS := arith_setL (p := fun O (x : ℕ × ℕ) c => survC E O x.1 x.2 (Nat.unpair c)) h1
  have hS' := arith_setL (p := fun O (x : ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) c =>
    c ∈ x.2.2 ∧ neC E.toHitData O x.1 x.2.1 (Nat.unpair c)) h2
  unfold MarkC
  refine ArithOn.and ?_ (ArithOn.ex (ArithOn.ex (ArithOn.and
    (hS.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.fst))) (ArithOn.and
    (hS'.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))) Primrec.snd))
    (ArithOn.and (ArithOn.lt ?_ ?_) (ArithOn.le ?_ ?_))))))
  · arith [hsq, hbs]
  all_goals arith [hdm, hbs]

theorem arith_excC : ArithOn fun O (x : ℕ × ℕ) => excC E O x.1 x.2 := by
  have hbs := hE.hit.bs
  have hm := arith_markC hE
  have hg : ArithOn fun _ (x : ℕ × ℕ) => grpC E.toHitData x.1 x.2 := by
    have hs0 := hE.hit
    unfold grpC
    arith [hbs, primrec_Nk']
  have hc : ArithOn fun O (x : ℕ × ℕ × ℕ × ℕ × ℕ) => cellS (O 2) (O 3) x.1 x.2 := by
    unfold cellS
    exact ArithOn.and (ArithOn.not ((arith_aboveC 2).comp (by arith))) (ArithOn.and
      (ArithOn.not (ArithOn.mem 2 (primrec_dcode.comp (by arith)))) (ArithOn.and
      (ArithOn.not ((arith_aboveC 3).comp (by arith)))
      (ArithOn.not (ArithOn.mem 3 (primrec_dcode.comp (by arith))))))
  unfold excC
  refine ArithOn.ex (ArithOn.and (hg.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    Primrec.snd)) (ArithOn.ex (ArithOn.and ?_ (ArithOn.and ?_
    (ArithOn.ex (ArithOn.and (hm.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp
      Primrec.fst)) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
      (hc.comp (Primrec.pair (hbs.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd))))))))
  · exact ArithOn.all (ArithOn.imp (ArithOn.fmem Primrec.snd (by arith)) (ArithOn.lt Primrec.snd
      (by arith)))
  · exact ArithOn.lt (primrec_card' (by arith)) (Primrec.const _)

end ArithExc

end E1154.CTM
