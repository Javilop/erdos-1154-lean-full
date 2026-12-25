import Mathlib
import TopologyByExample.Forcing.FilterMiller.Calculus
import E1154.CTM.RealsArith

/-!
# Sets of the plane built inside a transitive model (WP1, for WP3's assembly)

`set2In_prod`: the square of a set of reals of `N` is a set of `N` (the codes of its points
form the product `ZFSet.prod` of two sets of `N`). `set2In_inter_sq`: the part of a set of
the plane of `N` in a rational square `[-C, C]²` is a set of `N`, by separation in `N` with
a formula that reads the bounds `-C ≤ x ≤ C` from the cut of `x`
(`boxPred_flat_cut`).

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `TransitiveModel.prod_mem`,
`TransitiveModel.inter_mem`, `TransitiveModel.sep_mem_of_definable`, `Delta0Pred.isPair`,
`DefinablePred.ex'` (used here); nothing on sets of codes of reals. Mathlib: none (no
transitive models). `gh search code --language lean` "codeSet2", "square of a set of reals
transitive model": nothing.
-/

open Set

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller ForcingToolkit.CTM

noncomputable section

/-! ## Squares -/

theorem codeSet2_prod (S T : Set ℝ) :
    codeSet2.{u} (S ×ˢ T) = ZFSet.prod (codeSet.{u} S) (codeSet.{u} T) := by
  ext z
  rw [mem_codeSet2, ZFSet.mem_prod]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, mem_codeSet.mpr ⟨p.1, h1, rfl⟩, _, mem_codeSet.mpr ⟨p.2, h2, rfl⟩, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_codeSet.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_codeSet.mp hb
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- The square of a set of reals of `N` is a set of the plane of `N`. -/
theorem set2In_prod {S : Set ℝ} (hS : SetIn N S) : Set2In N (S ×ˢ S) := by
  unfold Set2In
  rw [codeSet2_prod]
  exact TransitiveModel.prod_mem hS hS

/-! ## Bounded parts -/

/-- `dy (a, b, n) < q`, in natural numbers (`cut_ratCast`). -/
def ratLt (q : ℚ) (a b n : ℕ) : Prop :=
  a * q.den + (-q.num).toNat * 2 ^ n < q.num.toNat * 2 ^ n + b * q.den

/-- `-C ≤ x ≤ C` read from the numbers of the cut of `x`: the cut lies in the cut of `C` and
contains the cut of `-C`. -/
def boxPred (C : ℚ) (A : Set ℕ) : Prop :=
  (∀ a b n : ℕ, Nat.pair a (Nat.pair b n) ∈ A → ratLt C a b n) ∧
  (∀ a b n : ℕ, ratLt (-C) a b n → Nat.pair a (Nat.pair b n) ∈ A)

theorem subset_cut_ratCast_iff (q : ℚ) (x : ℝ) :
    (∀ a b n : ℕ, Nat.pair a (Nat.pair b n) ∈ flat (cut x) → ratLt q a b n) ↔
      cut x ⊆ cut (q : ℝ) := by
  constructor
  · rintro h ⟨a, b, n⟩ ht
    exact (cut_ratCast_flat q a b n).mpr (h a b n (pair_mem_flat.mpr ht))
  · intro h a b n ht
    exact (cut_ratCast_flat q a b n).mp (h (pair_mem_flat.mp ht))

theorem cut_ratCast_subset_iff (q : ℚ) (x : ℝ) :
    (∀ a b n : ℕ, ratLt q a b n → Nat.pair a (Nat.pair b n) ∈ flat (cut x)) ↔
      cut (q : ℝ) ⊆ cut x := by
  constructor
  · rintro h ⟨a, b, n⟩ ht
    exact pair_mem_flat.mp (h a b n ((cut_ratCast_flat q a b n).mp ht))
  · intro h a b n ht
    exact pair_mem_flat.mpr (h ((cut_ratCast_flat q a b n).mpr ht))

theorem boxPred_flat_cut (C : ℚ) (x : ℝ) :
    boxPred C (flat (cut x)) ↔ -(C : ℝ) ≤ x ∧ x ≤ C := by
  rw [boxPred, subset_cut_ratCast_iff, cut_ratCast_subset_iff, cut_subset_cut, cut_subset_cut,
    Rat.cast_neg, and_comm]

theorem definable_boxPred (C : ℚ) (i : ℕ) :
    DefinablePred N (fun ρ => boxPred C (rd ℕ (ρ i))) := by
  unfold boxPred ratLt
  rdef [Term.natPair]

/-- The codes of the points of a box, among pairs of sets of `N`. -/
def boxCode (N : Set ZFSet.{u}) (C : ℚ) (z : ZFSet.{u}) : Prop :=
  ∃ a ∈ N, ∃ b ∈ N, z = ZFSet.pair a b ∧ boxPred C (rd ℕ a) ∧ boxPred C (rd ℕ b)

theorem definable_boxCode (C : ℚ) : Definable1 N (boxCode N C) := by
  have h0 : DefinablePred N (fun ρ => ρ 2 = ZFSet.pair (ρ 1) (ρ 0) ∧
      boxPred C (rd ℕ (ρ 1)) ∧ boxPred C (rd ℕ (ρ 0))) :=
    (Delta0Pred.isPair TransitiveModel.trans TransitiveModel.nonempty 1 0 2).toDefinable.and
      ((definable_boxPred C 1).and (definable_boxPred C 0))
  have h1 : DefinablePred N (fun ρ => ∃ b ∈ N, ρ 1 = ZFSet.pair (ρ 0) b ∧
      boxPred C (rd ℕ (ρ 0)) ∧ boxPred C (rd ℕ b)) :=
    DefinablePred.ex' (P := fun b ρ => ρ 1 = ZFSet.pair (ρ 0) b ∧
      boxPred C (rd ℕ (ρ 0)) ∧ boxPred C (rd ℕ b)) h0
  exact DefinablePred.ex' (P := fun a ρ => ∃ b ∈ N, ρ 0 = ZFSet.pair a b ∧
      boxPred C (rd ℕ a) ∧ boxPred C (rd ℕ b)) h1

theorem codeSet2_inter_sq {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) (C : ℚ) :
    codeSet2.{u} (Y ∩ (Icc (-(C : ℝ)) C ×ˢ Icc (-(C : ℝ)) C)) =
      ZFSet.sep (boxCode N C) (codeSet2.{u} Y) := by
  ext z
  rw [mem_codeSet2, ZFSet.mem_sep, mem_codeSet2]
  constructor
  · rintro ⟨p, ⟨hp, ⟨h1, h2⟩, h3, h4⟩, rfl⟩
    obtain ⟨hx, hy⟩ := hY.fst_mem hp
    refine ⟨⟨p, hp, rfl⟩, realCode p.1, hx, realCode p.2, hy, rfl, ?_, ?_⟩
    · rw [rd_realCode, boxPred_flat_cut]
      exact ⟨h1, h2⟩
    · rw [rd_realCode, boxPred_flat_cut]
      exact ⟨h3, h4⟩
  · rintro ⟨⟨p, hp, rfl⟩, a, -, b, -, hab, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hab
    rw [rd_realCode, boxPred_flat_cut] at ha hb
    exact ⟨p, ⟨hp, ha, hb⟩, rfl⟩

/-- The part of a set of the plane of `N` in a rational square is a set of `N`. -/
theorem set2In_inter_sq {Y : Set (ℝ × ℝ)} (hY : Set2In N Y) (C : ℚ) :
    Set2In N (Y ∩ (Icc (-(C : ℝ)) C ×ˢ Icc (-(C : ℝ)) C)) := by
  unfold Set2In
  rw [codeSet2_inter_sq hY C]
  exact TransitiveModel.sep_mem_of_definable (definable_boxCode C) hY

end

end E1154.CTM
