import Mathlib
import E1154.CTM.RealsArith
import E1154.CTM.DimensionDef
import E1154.CTM.AssemblyTail

/-!
# The integer shears keep sets of the model and their internal dimension (WP1, for WP3)

`ShearClosed K` (`AssemblyTail`, Proposition `tail`) asks that the shear
`(u, v) ↦ (u, v + z u)`, `z ∈ ℤ`, sends sets of the plane of the model to sets of the model and
keeps `dim > s` computed with the plane codes of the model. For the coding of a transitive model
`N` (`pairs = Set2In N`, `planeCode = PlaneCodeIn N`) this is `shearClosed_of_model`.

* Sets (`set2In_shear`): for `z = ±1` the codes of the sheared set are cut out of
  `P(ω)^N × P(ω)^N` by a formula over `N` (the cut of `v ± u` from the cuts of `u` and `v`,
  `AddF`, `NegF`), and `shear (z + w) = shear w ∘ shear z` gives every `z`.
* Dimension (`planeDimGt_shear`): a plane code `e` of exponent `d'` covering the sheared set
  gives the code `shearCode z m0 e` (each cell replaced by the `2|z| + 3` cells of its column
  that meet its preimage, nothing below the level `m0`). It covers the set, it has exponent
  `d > d'` from some level on, and it is arithmetical in `e`, so it belongs to `N`.

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `FilterMiller.Calculus` (`rdef`,
`Term.natPair`), `PartitionForcing.Definability` (`zfdef`), `TransitiveModel.powersetIn`,
`sep_mem_of_definable`, `prod_mem`. Mathlib: `Int.floor`, `Int.card_Icc`. Nothing on codes of
plane sets or on images of coded sets under maps.
-/

open Set

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller Erdos1154 ForcingToolkit.CTM

noncomputable section

/-! ## Shears compose -/

theorem shear_zero (Y : Set (ℝ × ℝ)) : shear 0 Y = Y := by
  unfold shear
  simp only [Int.cast_zero, zero_mul, add_zero, Prod.mk.eta, Set.image_id']

theorem shear_add (z w : ℤ) (Y : Set (ℝ × ℝ)) : shear (z + w) Y = shear w (shear z Y) := by
  unfold shear
  rw [Set.image_image]
  refine Set.image_congr fun p _ => Prod.ext rfl ?_
  dsimp only
  push_cast
  ring

/-! ## Formulas for the cuts of `x + y` and `-x` -/

/-- Membership in the cut of `x + y`, read from the numbers of the cuts of `x` and `y`. -/
def AddF (A B : Set ℕ) (m : ℕ) : Prop :=
  ∃ a b n : ℕ, m = Nat.pair a (Nat.pair b n) ∧
    ∃ t1 t2 t3 : ℕ, Nat.pair t1 (Nat.pair t2 t3) ∈ A ∧
    ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∈ B ∧
      a * 2 ^ (t3 + s3) + (t2 * 2 ^ s3 + s2 * 2 ^ t3) * 2 ^ n <
        (t1 * 2 ^ s3 + s1 * 2 ^ t3) * 2 ^ n + b * 2 ^ (t3 + s3)

/-- Membership in the cut of `-x`, read from the numbers of the cut of `x`. -/
def NegF (A : Set ℕ) (m : ℕ) : Prop :=
  ∃ a b n : ℕ, m = Nat.pair a (Nat.pair b n) ∧
    ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∉ A ∧
      a * 2 ^ s3 + s1 * 2 ^ n < s2 * 2 ^ n + b * 2 ^ s3

theorem flat_cut_add (x y : ℝ) : flat (cut (x + y)) = {m | AddF (flat (cut x)) (flat (cut y)) m} := by
  rw [flat_eq (cut_add_flat x y)]
  rfl

theorem flat_cut_neg (x : ℝ) : flat (cut (-x)) = {m | NegF (flat (cut x)) m} := by
  rw [flat_eq (cut_neg_flat x)]
  rfl

/-- `C` is the set of the numbers satisfying `F`, as two implications. -/
def SetEqF (C : Set ℕ) (F : ℕ → Prop) : Prop := (∀ m, m ∈ C → F m) ∧ ∀ m, F m → m ∈ C

theorem setEqF_iff {C : Set ℕ} {F : ℕ → Prop} : SetEqF C F ↔ C = {m | F m} := by
  constructor
  · rintro ⟨h1, h2⟩
    ext m
    exact ⟨h1 m, h2 m⟩
  · rintro rfl
    exact ⟨fun _ h => h, fun _ h => h⟩

variable {N : Set ZFSet.{u}} [TransitiveModel N]

theorem definable_setEq_add (i j k : ℕ) :
    DefinablePred N (fun ρ => SetEqF (rd ℕ (ρ k)) (AddF (rd ℕ (ρ i)) (rd ℕ (ρ j)))) := by
  unfold SetEqF AddF
  rdef [Term.natPair]

theorem definable_setEq_neg (i k : ℕ) :
    DefinablePred N (fun ρ => SetEqF (rd ℕ (ρ k)) (NegF (rd ℕ (ρ i)))) := by
  unfold SetEqF NegF
  rdef [Term.natPair]

/-! ## The sheared sets belong to the model -/

/-- The subsets of `ω` in `N`. -/
abbrev PN (N : Set ZFSet.{u}) [TransitiveModel N] : ZFSet.{u} :=
  TransitiveModel.powersetIn N ZFSet.omega

theorem realCode_mem_PN {x : ℝ} (hx : x ∈ RealsIn N) : realCode.{u} x ∈ PN N :=
  (TransitiveModel.mem_powersetIn TransitiveModel.omega_mem).mpr
    ⟨hx, ZFSet.mem_powerset.mp (realCode_mem_powerset x)⟩

theorem eq_realCode_of_rd {c : ZFSet.{u}} (hc : c ∈ PN N) {w : ℝ} (h : rd ℕ c = flat (cut w)) :
    c = realCode.{u} w := by
  have hcω := ((TransitiveModel.mem_powersetIn TransitiveModel.omega_mem).mp hc).2
  rw [← st_rd_of_subset hcω, h, st_flat]
  rfl

/-- The codes of `shear 1 Y`: pairs `(a, c)` with `(a, b)` a code of a point of `Y` and `c` the
code of `v + u`. -/
def ShearP1 (N : Set ZFSet.{u}) (Yc x : ZFSet.{u}) : Prop :=
  ∃ a ∈ N, ∃ c ∈ N, x = ZFSet.pair a c ∧ ∃ b ∈ N, ZFSet.pair a b ∈ Yc ∧
    SetEqF (rd ℕ c) (AddF (rd ℕ b) (rd ℕ a))

/-- The codes of `shear (-1) Y`: as `ShearP1`, through the code `a'` of `-u`. -/
def ShearPm (N : Set ZFSet.{u}) (Yc x : ZFSet.{u}) : Prop :=
  ∃ a ∈ N, ∃ c ∈ N, x = ZFSet.pair a c ∧ ∃ b ∈ N, ZFSet.pair a b ∈ Yc ∧
    ∃ a' ∈ N, SetEqF (rd ℕ a') (NegF (rd ℕ a)) ∧ SetEqF (rd ℕ c) (AddF (rd ℕ b) (rd ℕ a'))

theorem definable_shearP1 {Yc : ZFSet.{u}} (hYc : Yc ∈ N) : Definable1 N (ShearP1 N Yc) := by
  have h := definable_setEq_add (N := N) 0 2 1
  unfold ShearP1
  zfdef [h]

theorem definable_shearPm {Yc : ZFSet.{u}} (hYc : Yc ∈ N) : Definable1 N (ShearPm N Yc) := by
  have h1 := definable_setEq_neg (N := N) 3 0
  have h2 := definable_setEq_add (N := N) 1 0 2
  unfold ShearPm
  zfdef [h1, h2]

theorem codeSet2_shear_one {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) :
    E1154.CTM.codeSet2.{u} (shear 1 Y) =
      ZFSet.sep (ShearP1 N (E1154.CTM.codeSet2.{u} Y)) (ZFSet.prod (PN N) (PN N)) := by
  ext x
  rw [mem_codeSet2, ZFSet.mem_sep, ZFSet.mem_prod]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hu, hv⟩ := hY.fst_mem hp
    have hw : p.2 + p.1 ∈ RealsIn N := realsIn_add hv hu
    simp only [Int.cast_one, one_mul]
    refine ⟨⟨_, realCode_mem_PN hu, _, realCode_mem_PN hw, rfl⟩, realCode p.1, hu,
      realCode (p.2 + p.1), hw, rfl, realCode p.2, hv, planeCode_mem_codeSet2.mpr hp, ?_⟩
    rw [rd_realCode, rd_realCode, rd_realCode, setEqF_iff, ← flat_cut_add]
  · rintro ⟨⟨a0, -, c0, hc0, hx0⟩, a, -, c, -, rfl, b, -, hab, hrel⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hx0
    obtain ⟨p, hp, hpe⟩ := mem_codeSet2.mp hab
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpe
    rw [rd_realCode, rd_realCode, setEqF_iff, ← flat_cut_add] at hrel
    refine ⟨(p.1, p.2 + ((1 : ℤ) : ℝ) * p.1), ⟨p, hp, rfl⟩, ?_⟩
    simp only [Int.cast_one, one_mul]
    rw [eq_realCode_of_rd hc0 hrel]
    rfl

theorem codeSet2_shear_neg_one {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) :
    E1154.CTM.codeSet2.{u} (shear (-1) Y) =
      ZFSet.sep (ShearPm N (E1154.CTM.codeSet2.{u} Y)) (ZFSet.prod (PN N) (PN N)) := by
  ext x
  rw [mem_codeSet2, ZFSet.mem_sep, ZFSet.mem_prod]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hu, hv⟩ := hY.fst_mem hp
    have hnu : -p.1 ∈ RealsIn N := realsIn_neg hu
    have hw : p.2 + -p.1 ∈ RealsIn N := realsIn_add hv hnu
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    refine ⟨⟨_, realCode_mem_PN hu, _, realCode_mem_PN hw, rfl⟩, realCode p.1, hu,
      realCode (p.2 + -p.1), hw, rfl, realCode p.2, hv, planeCode_mem_codeSet2.mpr hp,
      realCode (-p.1), hnu, ?_, ?_⟩
    · rw [rd_realCode, rd_realCode, setEqF_iff, ← flat_cut_neg]
    · rw [rd_realCode, rd_realCode, rd_realCode, setEqF_iff, ← flat_cut_add]
  · rintro ⟨⟨a0, -, c0, hc0, hx0⟩, a, -, c, -, rfl, b, -, hab, a', -, hneg, hrel⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hx0
    obtain ⟨p, hp, hpe⟩ := mem_codeSet2.mp hab
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpe
    rw [rd_realCode, setEqF_iff, ← flat_cut_neg] at hneg
    rw [hneg, rd_realCode, setEqF_iff, ← flat_cut_add] at hrel
    refine ⟨(p.1, p.2 + ((-1 : ℤ) : ℝ) * p.1), ⟨p, hp, rfl⟩, ?_⟩
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [eq_realCode_of_rd hc0 hrel]
    rfl

theorem set2In_shear_one {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) : Set2In N (shear 1 Y) := by
  unfold Set2In
  rw [codeSet2_shear_one hY]
  have hP : PN N ∈ N := TransitiveModel.powersetIn_mem TransitiveModel.omega_mem
  exact TransitiveModel.sep_mem_of_definable (definable_shearP1 hY)
    (TransitiveModel.prod_mem hP hP)

theorem set2In_shear_neg_one {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) : Set2In N (shear (-1) Y) := by
  unfold Set2In
  rw [codeSet2_shear_neg_one hY]
  have hP : PN N ∈ N := TransitiveModel.powersetIn_mem TransitiveModel.omega_mem
  exact TransitiveModel.sep_mem_of_definable (definable_shearPm hY)
    (TransitiveModel.prod_mem hP hP)

/-- **The sheared sets of the plane of `N` belong to `N`.** -/
theorem set2In_shear {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) (z : ℤ) : Set2In N (shear z Y) := by
  induction z using Int.induction_on with
  | zero => rwa [shear_zero]
  | succ i ih =>
    rw [shear_add]
    exact set2In_shear_one ih
  | pred i ih =>
    rw [sub_eq_add_neg, shear_add]
    exact set2In_shear_neg_one ih

/-! ## The sheared code -/

/-- The cells of `e` at the level `m ≥ m0`, each replaced by the `2|z| + 3` cells of its column
around the preimage of the cell under the shear; no cells below `m0`. -/
def shearCode (z : ℤ) (m0 : ℕ) (e : PlaneCode) : PlaneCode := fun m =>
  if m0 ≤ m then
    (e m ×ˢ Finset.Icc (-((z.natAbs : ℤ) + 1)) ((z.natAbs : ℤ) + 1)).image
      fun cd => (cd.1.1, cd.1.2 - z * cd.1.1 + cd.2)
  else ∅

theorem card_shearCode_le (z : ℤ) (m0 : ℕ) (e : PlaneCode) (m : ℕ) :
    ((shearCode z m0 e m).card : ℝ) ≤ (2 * z.natAbs + 3) * (e m).card := by
  unfold shearCode
  split_ifs
  · have hI : (Finset.Icc (-((z.natAbs : ℤ) + 1)) ((z.natAbs : ℤ) + 1)).card =
        2 * z.natAbs + 3 := by
      rw [Int.card_Icc]
      omega
    calc ((Finset.image _ _).card : ℝ) ≤
          ((e m ×ˢ Finset.Icc (-((z.natAbs : ℤ) + 1)) ((z.natAbs : ℤ) + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ = (2 * z.natAbs + 3) * (e m).card := by
          rw [Finset.card_product, hI]
          push_cast
          ring
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem exists_shearCode_exp {e : PlaneCode} {d d' : ℝ} (hdd : d' < d) (he : HasExponent e d')
    (z : ℤ) : ∃ m0, HasExponent (shearCode z m0 e) d := by
  obtain ⟨n0, hn0⟩ := exists_linear_le_rpow (sub_pos.mpr hdd)
  refine ⟨max n0 (z.natAbs + 1), fun m hm => ?_⟩
  by_cases h : max n0 (z.natAbs + 1) ≤ m
  · have h1 := hn0 m (le_trans (le_max_left _ _) h)
    have h2 : (2 * z.natAbs + 3 : ℝ) ≤ 2 * m + 1 := by
      have := le_trans (le_max_right _ _) h
      exact_mod_cast (by omega : 2 * z.natAbs + 3 ≤ 2 * m + 1)
    calc ((shearCode z (max n0 (z.natAbs + 1)) e m).card : ℝ)
        ≤ (2 * z.natAbs + 3) * (e m).card := card_shearCode_le z _ e m
      _ ≤ (2 : ℝ) ^ ((d - d') * m) * (2 : ℝ) ^ (d' * m) :=
          mul_le_mul (h2.trans h1) (he m hm) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (d * m) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
  · simp only [shearCode, if_neg h, Finset.card_empty, Nat.cast_zero]
    positivity

/-- A point whose shear lies in a cell lies in one of the `2|z| + 3` cells of the column. -/
theorem mem_cell2_of_shear {z : ℤ} {m : ℕ} {c : ℤ × ℤ} {p : ℝ × ℝ}
    (h : ((p.1, p.2 + (z : ℝ) * p.1) : ℝ × ℝ) ∈ cell2 m c) :
    ∃ dd ∈ Finset.Icc (-((z.natAbs : ℤ) + 1)) ((z.natAbs : ℤ) + 1),
      p ∈ cell2 m (c.1, c.2 - z * c.1 + dd) := by
  obtain ⟨⟨hu1, hu2⟩, ⟨hw1, hw2⟩⟩ := h
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  dsimp only at hu1 hu2 hw1 hw2
  rw [div_le_iff₀ hP] at hu1 hw1
  rw [le_div_iff₀ hP] at hu2 hw2
  set k : ℤ := ⌊p.2 * 2 ^ m⌋ with hkdef
  have hk1 : (k : ℝ) ≤ p.2 * 2 ^ m := Int.floor_le _
  have hk2 : p.2 * 2 ^ m < k + 1 := Int.lt_floor_add_one _
  have hU : |(c.1 : ℝ) - p.1 * 2 ^ m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hzU : |(z : ℝ) * ((c.1 : ℝ) - p.1 * 2 ^ m)| ≤ |(z : ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hU
  obtain ⟨hz1, hz2⟩ := abs_le.mp hzU
  have hid : p.2 * 2 ^ m - ((c.2 : ℝ) - z * c.1) =
      ((p.2 + z * p.1) * 2 ^ m - c.2) + z * ((c.1 : ℝ) - p.1 * 2 ^ m) := by ring
  refine ⟨k - (c.2 - z * c.1), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have : ((-((z.natAbs : ℤ) + 1) : ℤ) : ℝ) < ((k - (c.2 - z * c.1) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact (Int.cast_lt.mp this).le
  · have : ((k - (c.2 - z * c.1) : ℤ) : ℝ) ≤ (((z.natAbs : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · have hk : c.2 - z * c.1 + (k - (c.2 - z * c.1)) = k := by ring
    rw [hk]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (div_le_iff₀ hP).mpr hu1
    · exact (le_div_iff₀ hP).mpr hu2
    · exact (div_le_iff₀ hP).mpr hk1
    · exact (le_div_iff₀ hP).mpr hk2.le

theorem shear_subset_limsupSet {Y : Set (ℝ × ℝ)} {e : PlaneCode} {z : ℤ}
    (h : shear z Y ⊆ limsupSet cell2 e) (m0 : ℕ) :
    Y ⊆ limsupSet cell2 (shearCode z m0 e) := by
  intro p hp M
  obtain ⟨m, hm, c, hc, hpc⟩ := h ⟨p, hp, rfl⟩ (max M m0)
  obtain ⟨dd, hdd, hmem⟩ := mem_cell2_of_shear hpc
  refine ⟨m, le_trans (le_max_left _ _) hm, (c.1, c.2 - z * c.1 + dd), ?_, hmem⟩
  unfold shearCode
  rw [if_pos (le_trans (le_max_right _ _) hm)]
  exact Finset.mem_image.mpr ⟨(c, dd), Finset.mem_product.mpr ⟨hc, hdd⟩, rfl⟩

/-! ## The sheared code belongs to the model -/

theorem mem_planeGraph_shearCode {z : ℤ} {m0 : ℕ} {e : PlaneCode} {n a b p q : ℕ} :
    (n, (a, b), (p, q)) ∈ planeGraph (shearCode z m0 e) ↔ m0 ≤ n ∧
      ∃ a' b' p' q' : ℕ, Nat.pair n (Nat.pair (Nat.pair a' b') (Nat.pair p' q')) ∈
        flat2 (planeGraph e) ∧ a + b' = a' + b ∧
        ∃ d1 d2 : ℕ, d1 ≤ z.natAbs + 1 ∧ d2 ≤ z.natAbs + 1 ∧
          p + q' + z.toNat * a' + (-z).toNat * b' + d2 =
            p' + q + z.toNat * b' + (-z).toNat * a' + d1 := by
  show ((a : ℤ) - b, (p : ℤ) - q) ∈ shearCode z m0 e n ↔ _
  unfold shearCode
  split_ifs with hn
  · constructor
    · intro h
      obtain ⟨⟨⟨i, j⟩, dd⟩, hmem, heq⟩ := Finset.mem_image.mp h
      rw [Finset.mem_product, Finset.mem_Icc] at hmem
      obtain ⟨hij, hd1, hd2⟩ := hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨heq1, heq2⟩ := heq
      have E2 := Int.toNat_sub_toNat_neg j
      have E3 := Int.toNat_sub_toNat_neg i
      have E4 := Int.toNat_sub_toNat_neg z
      have E5 := Int.toNat_sub_toNat_neg dd
      refine ⟨hn, i.toNat, (-i).toNat, j.toNat, (-j).toNat, ?_, by omega, dd.toNat, (-dd).toNat,
        by omega, by omega, ?_⟩
      · rw [pair_mem_flat2]
        show (((i.toNat : ℕ) : ℤ) - ((-i).toNat : ℕ), ((j.toNat : ℕ) : ℤ) - ((-j).toNat : ℕ)) ∈ e n
        rw [E3, E2]
        exact hij
      · have key : (p : ℤ) + ((-j).toNat : ℤ) + (z.toNat : ℤ) * (i.toNat : ℤ) +
            ((-z).toNat : ℤ) * ((-i).toNat : ℤ) + ((-dd).toNat : ℤ) =
            (j.toNat : ℤ) + q + (z.toNat : ℤ) * ((-i).toNat : ℤ) + ((-z).toNat : ℤ) * (i.toNat : ℤ) +
              (dd.toNat : ℤ) := by
          linear_combination (-1 : ℤ) * heq2 - E2 + ((z.toNat : ℤ) - (-z).toNat) * E3 + i * E4 - E5
        exact_mod_cast key
    · rintro ⟨-, a', b', p', q', hmem, hab, d1, d2, hd1, hd2, heq⟩
      rw [pair_mem_flat2] at hmem
      refine Finset.mem_image.mpr ⟨(((a' : ℤ) - b', (p' : ℤ) - q'), (d1 : ℤ) - d2),
        Finset.mem_product.mpr ⟨hmem, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      have heq' := congrArg (Nat.cast : ℕ → ℤ) heq
      push_cast at heq'
      have E4 := Int.toNat_sub_toNat_neg z
      refine Prod.ext ?_ ?_
      · dsimp only
        omega
      · dsimp only
        linear_combination (-1 : ℤ) * heq' + ((a' : ℤ) - b') * E4
  · simp only [hn, false_and, Finset.notMem_empty]

theorem planeCodeIn_shearCode {e : PlaneCode} (he : PlaneCodeIn N e) (z : ℤ) (m0 : ℕ) :
    PlaneCodeIn N (shearCode z m0 e) := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {x : ℕ | ∃ n a b p q : ℕ,
      x = Nat.pair n (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∧ m0 ≤ n ∧
      ∃ a' b' p' q' : ℕ, Nat.pair n (Nat.pair (Nat.pair a' b') (Nat.pair p' q')) ∈ rd ℕ (ρ 0) ∧
        a + b' = a' + b ∧ ∃ d1 d2 : ℕ, d1 ≤ z.natAbs + 1 ∧ d2 ≤ z.natAbs + 1 ∧
          p + q' + z.toNat * a' + (-z).toNat * b' + d2 =
            p' + q + z.toNat * b' + (-z).toNat * a' + d1}) := by
    rdef [Term.natPair]
  have h := STerm.real_of hT (ρ := fun _ => st.{u} (planeGraph e)) (fun _ => he)
  simp only [rd_st_flat2] at h
  show Real N (planeGraph (shearCode z m0 e))
  refine real_flat2_iff.mp ?_
  rw [flat2_eq (fun n a b p q => mem_planeGraph_shearCode)]
  exact h

/-! ## Shear closure of the coding of a model -/

/-- `dim > s` computed with the plane codes of `N` passes to the sheared set. -/
theorem planeDimGt_shear {Y : Set (ℝ × ℝ)} {s : ℚ} (z : ℤ)
    (h : ∃ d : ℚ, s < d ∧ ∀ e : PlaneCode, PlaneCodeIn N e → HasExponent e d →
      ¬ Y ⊆ limsupSet cell2 e) :
    ∃ d : ℚ, s < d ∧ ∀ e : PlaneCode, PlaneCodeIn N e → HasExponent e d →
      ¬ shear z Y ⊆ limsupSet cell2 e := by
  obtain ⟨d, hsd, hd⟩ := h
  refine ⟨(s + d) / 2, by linarith, fun e he hexp hsub => ?_⟩
  have hlt : (((s + d) / 2 : ℚ) : ℝ) < (d : ℝ) := by
    have : (s : ℝ) < d := by exact_mod_cast hsd
    push_cast
    linarith
  obtain ⟨m0, hm0⟩ := exists_shearCode_exp hlt hexp z
  exact hd _ (planeCodeIn_shearCode he z m0) hm0 (shear_subset_limsupSet hsub m0)

/-- **`ShearClosed` for the coding of a transitive model**: sets of the plane are `Set2In N`
and plane codes are `PlaneCodeIn N`. -/
theorem shearClosed_of_model (K : Coding) (hpairs : ∀ Y, K.pairs Y ↔ Set2In N Y)
    (hplane : ∀ e, K.planeCode e ↔ PlaneCodeIn N e) : ShearClosed K := by
  intro z Y hY
  refine ⟨(hpairs _).mpr (set2In_shear ((hpairs Y).mp hY) z), fun s hs => ?_⟩
  unfold Coding.DimGt at hs ⊢
  simp only [hplane] at hs ⊢
  exact planeDimGt_shear z hs


/-! ## Fractional parts (the input `hX` of `trapAt_of`) -/

/-- The fractional part of a real of `N` is a real of `N`. -/
theorem realsIn_sub_floor {x : ℝ} (hx : x ∈ RealsIn N) : x - ⌊x⌋ ∈ RealsIn N := by
  have h := realsIn_ratCast (N := N) (⌊x⌋ : ℚ)
  rw [Rat.cast_intCast] at h
  rw [sub_eq_add_neg]
  exact realsIn_add hx (realsIn_neg h)

end

end E1154.CTM
