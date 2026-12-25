import Mathlib
import TopologyByExample.Forcing.FilterMiller.Calculus
import E1154.CTM.Reals

/-!
# The reals of a transitive model form a subfield of `ℝ` (WP1, S10)

The cut of `x + y`, `-x`, `x * y` and `x⁻¹` is given by a first-order formula in the cuts of
`x` and `y` with arithmetic on dyadic triples (`ForcingToolkit.CTM.cut_add`, `cut_neg`,
`cut_mul`, `cut_inv_of_pos`); the cut of a rational is arithmetic (`cut_ratCast`). We write
these formulas over the numbers of the triples (`flat`), with natural-number arithmetic and
`Nat.pair` only, and topology-by-example's definability calculus for transitive models
(`FilterMiller.STerm`, `STerm.real_of`, the `rdef` tactic) puts the resulting cuts in every
transitive model containing the cuts of `x` and `y`. So `RealsIn N` is a subfield of `ℝ`
(`realsInSubfield`).

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `PartitionTight.Uniform`
(`arithClosed_reals`: the reals of a model are closed under arithmetical definitions, as sets
of naturals), `FilterMiller.Calculus` (`rdef`, `Term.natPair`); neither gives the field
operations of `ℝ` on codes. Mathlib: none (no transitive models). `gh search code --language
lean`: "subfield reals transitive model", "Dedekind cut ZFSet" give nothing.
-/

open Set

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

noncomputable section

/-! ## Sets of triples as sets of their numbers -/

/-- A set of dyadic triples as the set of their numbers (`Coded` numbering of pairs). -/
def flat (T : Set (ℕ × ℕ × ℕ)) : Set ℕ := {m | (Coded.dec m : ℕ × ℕ × ℕ) ∈ T}

/-- A set of triples and the set of their numbers are the same subset of `ω`. -/
theorem st_flat (T : Set (ℕ × ℕ × ℕ)) : st.{u} (flat T) = st.{u} T := rfl

theorem real_flat_iff {N : Set ZFSet.{u}} {T : Set (ℕ × ℕ × ℕ)} :
    Real N (flat T) ↔ Real N T := by
  unfold FilterMiller.Real
  rw [st_flat]

theorem rd_st_flat (T : Set (ℕ × ℕ × ℕ)) : rd ℕ (st.{u} T) = flat T := by
  rw [← st_flat, rd_st]

theorem rd_realCode (x : ℝ) : rd ℕ (realCode.{u} x) = flat (cut x) := by
  rw [realCode, ← st_flat, rd_st]

theorem pair_mem_flat {T : Set (ℕ × ℕ × ℕ)} {a b n : ℕ} :
    Nat.pair a (Nat.pair b n) ∈ flat T ↔ (a, b, n) ∈ T := by
  show ((Nat.pair a (Nat.pair b n)).unpair.1, (Nat.pair a (Nat.pair b n)).unpair.2.unpair.1,
    (Nat.pair a (Nat.pair b n)).unpair.2.unpair.2) ∈ T ↔ _
  simp only [Nat.unpair_pair]

theorem flat_eq {T : Set (ℕ × ℕ × ℕ)} {Q : ℕ → ℕ → ℕ → Prop}
    (h : ∀ a b n, (a, b, n) ∈ T ↔ Q a b n) :
    flat T = {m | ∃ a b n : ℕ, m = Nat.pair a (Nat.pair b n) ∧ Q a b n} := by
  ext m
  constructor
  · intro hm
    refine ⟨m.unpair.1, m.unpair.2.unpair.1, m.unpair.2.unpair.2, by simp only [Nat.pair_unpair],
      ?_⟩
    rw [← h]
    exact hm
  · rintro ⟨a, b, n, rfl, hq⟩
    exact pair_mem_flat.mpr ((h a b n).mpr hq)

theorem exists_mem_flat {T : Set (ℕ × ℕ × ℕ)} {P : ℕ × ℕ × ℕ → Prop} :
    (∃ t ∈ T, P t) ↔ ∃ t1 t2 t3 : ℕ, Nat.pair t1 (Nat.pair t2 t3) ∈ flat T ∧ P (t1, t2, t3) := by
  simp only [pair_mem_flat, Prod.exists]

theorem exists_not_mem_flat {T : Set (ℕ × ℕ × ℕ)} {P : ℕ × ℕ × ℕ → Prop} :
    (∃ t, t ∉ T ∧ P t) ↔
      ∃ t1 t2 t3 : ℕ, Nat.pair t1 (Nat.pair t2 t3) ∉ flat T ∧ P (t1, t2, t3) := by
  simp only [pair_mem_flat, Prod.exists]

/-- A set of codes of plane cells (`planeGraph`) as the set of their numbers. -/
def flat2 (T : Set (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) : Set ℕ := {m | (Coded.dec m : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) ∈ T}

theorem st_flat2 (T : Set (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) : st.{u} (flat2 T) = st.{u} T := rfl

theorem real_flat2_iff {N : Set ZFSet.{u}} {T : Set (ℕ × (ℕ × ℕ) × (ℕ × ℕ))} :
    Real N (flat2 T) ↔ Real N T := by
  unfold FilterMiller.Real
  rw [st_flat2]

theorem rd_st_flat2 (T : Set (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) : rd ℕ (st.{u} T) = flat2 T := by
  rw [← st_flat2, rd_st]

theorem pair_mem_flat2 {T : Set (ℕ × (ℕ × ℕ) × (ℕ × ℕ))} {n a b p q : ℕ} :
    Nat.pair n (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ flat2 T ↔ (n, (a, b), (p, q)) ∈ T := by
  show (Coded.dec (Coded.enc ((n, (a, b), (p, q)) : ℕ × (ℕ × ℕ) × (ℕ × ℕ))) :
    ℕ × (ℕ × ℕ) × (ℕ × ℕ)) ∈ T ↔ _
  rw [Coded.dec_enc]

theorem flat2_eq {T : Set (ℕ × (ℕ × ℕ) × (ℕ × ℕ))} {Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ n a b p q, (n, (a, b), (p, q)) ∈ T ↔ Q n a b p q) :
    flat2 T = {m | ∃ n a b p q : ℕ, m = Nat.pair n (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∧
      Q n a b p q} := by
  ext m
  constructor
  · intro hm
    refine ⟨m.unpair.1, m.unpair.2.unpair.1.unpair.1, m.unpair.2.unpair.1.unpair.2,
      m.unpair.2.unpair.2.unpair.1, m.unpair.2.unpair.2.unpair.2,
      by simp only [Nat.pair_unpair], ?_⟩
    rw [← h]
    exact hm
  · rintro ⟨n, a, b, p, q, rfl, hq⟩
    exact pair_mem_flat2.mpr ((h n a b p q).mpr hq)

/-! ## The cut formulas over numbers -/

theorem cut_ratCast_flat (q : ℚ) : ∀ a b n : ℕ, (a, b, n) ∈ cut (q : ℝ) ↔
    a * q.den + (-q.num).toNat * 2 ^ n < q.num.toNat * 2 ^ n + b * q.den := by
  intro a b n
  rw [cut_ratCast]
  exact Iff.rfl

theorem cut_add_flat (x y : ℝ) : ∀ a b n : ℕ, (a, b, n) ∈ cut (x + y) ↔
    ∃ t1 t2 t3 : ℕ, Nat.pair t1 (Nat.pair t2 t3) ∈ flat (cut x) ∧
    ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∈ flat (cut y) ∧
      a * 2 ^ (t3 + s3) + (t2 * 2 ^ s3 + s2 * 2 ^ t3) * 2 ^ n < (t1 * 2 ^ s3 + s1 * 2 ^ t3) * 2 ^ n + b * 2 ^ (t3 + s3) := by
  intro a b n
  rw [cut_add, Set.mem_setOf_eq, exists_mem_flat]
  refine exists_congr fun t1 => exists_congr fun t2 => exists_congr fun t3 =>
    and_congr_right fun _ => ?_
  rw [exists_mem_flat]
  refine exists_congr fun s1 => exists_congr fun s2 => exists_congr fun s3 =>
    and_congr_right fun _ => ?_
  exact dy_lt_iff _ _

theorem cut_neg_flat (x : ℝ) : ∀ a b n : ℕ, (a, b, n) ∈ cut (-x) ↔
    ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∉ flat (cut x) ∧
      a * 2 ^ s3 + s1 * 2 ^ n < s2 * 2 ^ n + b * 2 ^ s3 := by
  intro a b n
  rw [cut_neg, Set.mem_setOf_eq, exists_not_mem_flat]
  refine exists_congr fun s1 => exists_congr fun s2 => exists_congr fun s3 =>
    and_congr_right fun _ => ?_
  exact dy_lt_iff _ _

theorem cut_mul_flat (x y : ℝ) : ∀ a b n : ℕ, (a, b, n) ∈ cut (x * y) ↔
    ∃ t1 t2 t3 : ℕ, Nat.pair t1 (Nat.pair t2 t3) ∈ flat (cut x) ∧
    ∃ u1 u2 u3 : ℕ, Nat.pair u1 (Nat.pair u2 u3) ∉ flat (cut x) ∧
    ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∈ flat (cut y) ∧
    ∃ v1 v2 v3 : ℕ, Nat.pair v1 (Nat.pair v2 v3) ∉ flat (cut y) ∧
      a * 2 ^ (t3 + s3) + (t1 * s2 + t2 * s1) * 2 ^ n < (t1 * s1 + t2 * s2) * 2 ^ n + b * 2 ^ (t3 + s3) ∧ a * 2 ^ (t3 + v3) + (t1 * v2 + t2 * v1) * 2 ^ n < (t1 * v1 + t2 * v2) * 2 ^ n + b * 2 ^ (t3 + v3) ∧ a * 2 ^ (u3 + s3) + (u1 * s2 + u2 * s1) * 2 ^ n < (u1 * s1 + u2 * s2) * 2 ^ n + b * 2 ^ (u3 + s3) ∧ a * 2 ^ (u3 + v3) + (u1 * v2 + u2 * v1) * 2 ^ n < (u1 * v1 + u2 * v2) * 2 ^ n + b * 2 ^ (u3 + v3) := by
  intro a b n
  rw [cut_mul, Set.mem_setOf_eq, exists_mem_flat]
  refine exists_congr fun t1 => exists_congr fun t2 => exists_congr fun t3 =>
    and_congr_right fun _ => ?_
  rw [exists_not_mem_flat]
  refine exists_congr fun u1 => exists_congr fun u2 => exists_congr fun u3 =>
    and_congr_right fun _ => ?_
  rw [exists_mem_flat]
  refine exists_congr fun s1 => exists_congr fun s2 => exists_congr fun s3 =>
    and_congr_right fun _ => ?_
  rw [exists_not_mem_flat]
  refine exists_congr fun v1 => exists_congr fun v2 => exists_congr fun v3 =>
    and_congr_right fun _ => ?_
  exact and_congr (dy_lt_iff _ _) (and_congr (dy_lt_iff _ _) (and_congr (dy_lt_iff _ _)
    (dy_lt_iff _ _)))

theorem cut_inv_flat {x : ℝ} (hx : 0 < x) : ∀ a b n : ℕ, (a, b, n) ∈ cut x⁻¹ ↔
    a ≤ b ∨ ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∉ flat (cut x) ∧
      (a * s1 + b * s2) < 2 ^ (n + s3) + (a * s2 + b * s1) := by
  intro a b n
  rw [cut_inv_of_pos hx, Set.mem_setOf_eq]
  refine or_congr (dy_nonpos_iff _) ?_
  rw [exists_not_mem_flat]
  refine exists_congr fun s1 => exists_congr fun s2 => exists_congr fun s3 =>
    and_congr_right fun _ => ?_
  exact dy_lt_one_iff _

/-! ## Environments -/

/-- The environment with two given sets in front. -/
def env2 (a b : ZFSet.{u}) : ℕ → ZFSet.{u} := fun i => if i = 0 then a else b

@[simp] theorem env2_zero (a b : ZFSet.{u}) : env2 a b 0 = a := by simp [env2]

@[simp] theorem env2_one (a b : ZFSet.{u}) : env2 a b 1 = b := by simp [env2]

theorem env2_mem {N : Set ZFSet.{u}} {a b : ZFSet.{u}} (ha : a ∈ N) (hb : b ∈ N) :
    ∀ i, env2 a b i ∈ N := fun i => by
  unfold env2
  split_ifs
  exacts [ha, hb]

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-! ## Closure of the reals of a model under the field operations -/

theorem realsIn_ratCast (q : ℚ) : (q : ℝ) ∈ RealsIn N := by
  have hT : STerm N (fun _ : ℕ → ZFSet.{u} => {m : ℕ | ∃ a b n : ℕ,
      m = Nat.pair a (Nat.pair b n) ∧
      a * q.den + (-q.num).toNat * 2 ^ n < q.num.toNat * 2 ^ n + b * q.den}) := by
    rdef [Term.natPair]
  refine real_flat_iff.mp ?_
  rw [flat_eq (cut_ratCast_flat q)]
  exact STerm.real hT

theorem realsIn_add {x y : ℝ} (hx : x ∈ RealsIn N) (hy : y ∈ RealsIn N) :
    x + y ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {m : ℕ | ∃ a b n : ℕ,
      m = Nat.pair a (Nat.pair b n) ∧
      ∃ t1 t2 t3 : ℕ, Nat.pair t1 (Nat.pair t2 t3) ∈ rd ℕ (ρ 0) ∧
      ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∈ rd ℕ (ρ 1) ∧
        a * 2 ^ (t3 + s3) + (t2 * 2 ^ s3 + s2 * 2 ^ t3) * 2 ^ n < (t1 * 2 ^ s3 + s1 * 2 ^ t3) * 2 ^ n + b * 2 ^ (t3 + s3)}) := by
    rdef [Term.natPair]
  have h := STerm.real_of hT (env2_mem hx hy)
  simp only [env2_zero, env2_one, rd_realCode] at h
  refine real_flat_iff.mp ?_
  rw [flat_eq (cut_add_flat x y)]
  exact h

theorem realsIn_neg {x : ℝ} (hx : x ∈ RealsIn N) : -x ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {m : ℕ | ∃ a b n : ℕ,
      m = Nat.pair a (Nat.pair b n) ∧
      ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∉ rd ℕ (ρ 0) ∧
        a * 2 ^ s3 + s1 * 2 ^ n < s2 * 2 ^ n + b * 2 ^ s3}) := by
    rdef [Term.natPair]
  have h := STerm.real_of hT (env2_mem hx hx)
  simp only [env2_zero, rd_realCode] at h
  refine real_flat_iff.mp ?_
  rw [flat_eq (cut_neg_flat x)]
  exact h

theorem realsIn_mul {x y : ℝ} (hx : x ∈ RealsIn N) (hy : y ∈ RealsIn N) :
    x * y ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {m : ℕ | ∃ a b n : ℕ,
      m = Nat.pair a (Nat.pair b n) ∧
      ∃ t1 t2 t3 : ℕ, Nat.pair t1 (Nat.pair t2 t3) ∈ rd ℕ (ρ 0) ∧
      ∃ u1 u2 u3 : ℕ, Nat.pair u1 (Nat.pair u2 u3) ∉ rd ℕ (ρ 0) ∧
      ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∈ rd ℕ (ρ 1) ∧
      ∃ v1 v2 v3 : ℕ, Nat.pair v1 (Nat.pair v2 v3) ∉ rd ℕ (ρ 1) ∧
        a * 2 ^ (t3 + s3) + (t1 * s2 + t2 * s1) * 2 ^ n < (t1 * s1 + t2 * s2) * 2 ^ n + b * 2 ^ (t3 + s3) ∧ a * 2 ^ (t3 + v3) + (t1 * v2 + t2 * v1) * 2 ^ n < (t1 * v1 + t2 * v2) * 2 ^ n + b * 2 ^ (t3 + v3) ∧ a * 2 ^ (u3 + s3) + (u1 * s2 + u2 * s1) * 2 ^ n < (u1 * s1 + u2 * s2) * 2 ^ n + b * 2 ^ (u3 + s3) ∧ a * 2 ^ (u3 + v3) + (u1 * v2 + u2 * v1) * 2 ^ n < (u1 * v1 + u2 * v2) * 2 ^ n + b * 2 ^ (u3 + v3)}) := by
    rdef [Term.natPair]
  have h := STerm.real_of hT (env2_mem hx hy)
  simp only [env2_zero, env2_one, rd_realCode] at h
  refine real_flat_iff.mp ?_
  rw [flat_eq (cut_mul_flat x y)]
  exact h

theorem realsIn_inv_of_pos {x : ℝ} (hx : x ∈ RealsIn N) (hpos : 0 < x) : x⁻¹ ∈ RealsIn N := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {m : ℕ | ∃ a b n : ℕ,
      m = Nat.pair a (Nat.pair b n) ∧
      (a ≤ b ∨ ∃ s1 s2 s3 : ℕ, Nat.pair s1 (Nat.pair s2 s3) ∉ rd ℕ (ρ 0) ∧
        (a * s1 + b * s2) < 2 ^ (n + s3) + (a * s2 + b * s1))}) := by
    rdef [Term.natPair]
  have h := STerm.real_of hT (env2_mem hx hx)
  simp only [env2_zero, rd_realCode] at h
  refine real_flat_iff.mp ?_
  rw [flat_eq (cut_inv_flat hpos)]
  exact h

theorem realsIn_inv {x : ℝ} (hx : x ∈ RealsIn N) : x⁻¹ ∈ RealsIn N := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have h := realsIn_neg (realsIn_inv_of_pos (realsIn_neg hx) (neg_pos.mpr hneg))
    rwa [inv_neg, neg_neg] at h
  · rw [inv_zero]
    exact_mod_cast realsIn_ratCast (N := N) 0
  · exact realsIn_inv_of_pos hx hpos

/-- **The reals of a transitive model form a subfield of `ℝ`.** -/
def realsInSubfield (N : Set ZFSet.{u}) [TransitiveModel N] : Subfield ℝ where
  carrier := RealsIn N
  zero_mem' := by exact_mod_cast realsIn_ratCast (N := N) 0
  one_mem' := by exact_mod_cast realsIn_ratCast (N := N) 1
  add_mem' := realsIn_add
  neg_mem' := realsIn_neg
  mul_mem' := realsIn_mul
  inv_mem' := fun _ hx => realsIn_inv hx

@[simp] theorem coe_realsInSubfield (N : Set ZFSet.{u}) [TransitiveModel N] :
    (realsInSubfield N : Set ℝ) = RealsIn N := rfl

/-! ## Full codes belong to every model -/

theorem lineCodeIn_fullCode (n0 : ℕ) : LineCodeIn N (fullCode n0) := by
  show Real N (lineGraph (fullCode n0))
  rw [lineGraph_fullCode]
  refine real_flat_iff.mp ?_
  rw [flat_eq (Q := fun a b n => n0 ≤ a ∧ n ≤ b + a * 2 ^ a ∧ b ≤ n + a * 2 ^ a)
    (fun a b n => Iff.rfl)]
  exact STerm.real (by rdef [Term.natPair])

theorem codeDimIn_le_one (S : Set ℝ) : codeDimIn N S ≤ 1 :=
  codeDim_le_one (fun n0 => lineCodeIn_fullCode n0) S

theorem planeCodeIn_fullCode2 (n0 : ℕ) : PlaneCodeIn N (fullCode2 n0) := by
  show Real N (planeGraph (fullCode2 n0))
  rw [planeGraph_fullCode2]
  refine real_flat2_iff.mp ?_
  rw [flat2_eq (Q := fun n a b p q =>
    (n0 ≤ n ∧ b ≤ a + n * 2 ^ n ∧ a ≤ b + n * 2 ^ n) ∧
    (n0 ≤ n ∧ q ≤ p + n * 2 ^ n ∧ p ≤ q + n * 2 ^ n)) (fun n a b p q => Iff.rfl)]
  exact STerm.real (by rdef [Term.natPair])

theorem codeDim2In_le_two (Y : Set (ℝ × ℝ)) : codeDim2In N Y ≤ 2 :=
  codeDim2_le_two (fun n0 => planeCodeIn_fullCode2 n0) Y

/-! ## Projections of plane codes of a model -/

theorem lineCodeIn_projCode {e : PlaneCode} (he : PlaneCodeIn N e) : LineCodeIn N (projCode e) := by
  show Real N (lineGraph (projCode e))
  refine real_flat_iff.mp ?_
  rw [flat_eq (Q := fun n a b => ∃ p q : ℕ,
    Nat.pair n (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ flat2 (planeGraph e))
    (fun n a b => by rw [lineGraph_projCode]; simp only [Set.mem_setOf_eq, pair_mem_flat2])]
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {m : ℕ | ∃ n a b : ℕ,
      m = Nat.pair n (Nat.pair a b) ∧ ∃ p q : ℕ,
        Nat.pair n (Nat.pair (Nat.pair a b) (Nat.pair p q)) ∈ rd ℕ (ρ 0)}) := by
    rdef [Term.natPair]
  have h := STerm.real_of hT (ρ := fun _ => st.{u} (planeGraph e)) (fun _ => he)
  simp only [rd_st_flat2] at h
  exact h

/-- The code dimension of a nonempty set of `N` is at most that of its square. -/
theorem codeDimIn_le_codeDim2In_sq {S : Set ℝ} (hS : S.Nonempty) :
    codeDimIn N S ≤ codeDim2In N (S ×ˢ S) :=
  codeDim_le_codeDim2_sq (fun _ he => lineCodeIn_projCode he) hS

end

end E1154.CTM
