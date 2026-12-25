module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat

/-!
# Finite lemmas for the slalom and finite games in Erdős problem 1154

An option is a finite set of words. A family is a finite set of options.
A requirement is another finite set of words. It is met when it is a subset
of the option chosen. The norm is the smallest size of a requirement that
no option in the family meets. Except for lower bounds on the full family,
the size or the structure of the alphabet is irrelevant.

This file concerns finite statements. It does not formalize forcing,
Hausdorff dimension, relative consistency, or the statements of problem 1154.
-/

@[expose] public section

namespace Erdos1154
open Finset

section Norm

variable {W : Type*} {A B : Finset (Finset W)} {D : Finset W}

/-- No option in the family meets this requirement. -/
def Miss (A : Finset (Finset W)) (D : Finset W) : Prop :=
  ∀ S ∈ A, ¬ D ⊆ S

/-- An actual witness exists. For a finite alphabet this fails precisely
when the entire alphabet is one of the options. -/
def Bounded (A : Finset (Finset W)) : Prop :=
  ∃ D, Miss A D

/-- The norm on bounded families. In particular, the empty family has norm zero. -/
noncomputable def width (A : Finset (Finset W)) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset W, D.card = n ∧ Miss A D}

theorem Miss.width_le (h : Miss A D) : width A ≤ D.card :=
  Nat.sInf_le (s := {n : ℕ | ∃ E : Finset W, E.card = n ∧ Miss A E}) ⟨D, rfl, h⟩

theorem Bounded.witness (h : Bounded A) :
    ∃ D : Finset W, D.card = width A ∧ Miss A D := by
  obtain ⟨D, hD⟩ := h
  exact Nat.sInf_mem (s := {n : ℕ | ∃ E : Finset W, E.card = n ∧ Miss A E})
    ⟨D.card, D, rfl, hD⟩

theorem Bounded.of_subset (h : Bounded B) (incl : A ⊆ B) : Bounded A := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, fun S hS => hD S (incl hS)⟩

theorem width_mono (h : Bounded B) (incl : A ⊆ B) : width A ≤ width B := by
  obtain ⟨D, e, hD⟩ := h.witness
  have hm : Miss A D := fun S hS => hD S (incl hS)
  exact hm.width_le.trans_eq e

theorem width_empty : width (∅ : Finset (Finset W)) = 0 := by
  have h : Miss (∅ : Finset (Finset W)) ∅ := by simp [Miss]
  exact Nat.eq_zero_of_le_zero (by simpa using h.width_le)

theorem realize (h : D.card < width A) : ∃ S ∈ A, D ⊆ S := by
  by_contra ht
  have hm : Miss A D := fun S hS e => ht ⟨S, hS, e⟩
  exact (not_lt.mpr hm.width_le) h

theorem width_pos_nonempty (h : 0 < width A) : A.Nonempty := by
  obtain ⟨S, hS, _⟩ := realize (D := ∅) (by simpa using h)
  exact ⟨S, hS⟩

theorem bounded_of_card_lt [Fintype W]
    (h : ∀ S ∈ A, S.card < Fintype.card W) : Bounded A := by
  refine ⟨univ, fun S hS sub => ?_⟩
  exact (not_le.mpr (h S hS)) (by simpa using card_le_card sub)

/-- All options of size at most b have norm b+1, provided b is below
the alphabet size. This gives the initial norm at a fresh slalom level. -/
theorem full_width [Fintype W] {b : ℕ} (h : b < Fintype.card W) :
    width ({S : Finset W | S.card ≤ b} : Finset (Finset W)) = b + 1 := by
  classical
  let F : Finset (Finset W) := {S : Finset W | S.card ≤ b}
  have bound : ∀ S ∈ F, S.card ≤ b := by simp [F]
  have hF : Bounded F := bounded_of_card_lt fun S hs => (bound S hs).trans_lt h
  change width F = b + 1
  apply le_antisymm
  · obtain ⟨D, -, e⟩ := exists_subset_card_eq
      (s := (univ : Finset W)) (n := b + 1) (by simpa using (Nat.succ_le_iff.mpr h))
    have hD : Miss F D := fun S hs sub => by
      have := (card_le_card sub).trans (bound S hs)
      omega
    exact hD.width_le.trans_eq e
  · obtain ⟨D, e, hm⟩ := hF.witness
    by_contra! hsmall
    exact hm D (by simp [F, e, Nat.lt_succ_iff.mp hsmall]) (Subset.refl _)

variable [DecidableEq W]

theorem width_union (ha : Bounded A) (hb : Bounded B) :
    width (A ∪ B) ≤ width A + width B := by
  obtain ⟨D, e, hD⟩ := ha.witness
  obtain ⟨E, f, hE⟩ := hb.witness
  have hm : Miss (A ∪ B) (D ∪ E) := by
    intro S hS sub
    rcases mem_union.mp hS with a | b
    · exact hD S a (subset_trans subset_union_left sub)
    · exact hE S b (subset_trans subset_union_right sub)
  exact hm.width_le.trans ((card_union_le D E).trans_eq (congrArg₂ Nat.add e f))

/-- Keep exactly the options containing the prescribed words. -/
def keep (A : Finset (Finset W)) (D : Finset W) : Finset (Finset W) :=
  A.filter fun S => D ⊆ S

@[simp] theorem mem_keep {S : Finset W} :
    S ∈ keep A D ↔ S ∈ A ∧ D ⊆ S := mem_filter

theorem width_keep (h : Bounded A) (D : Finset W) :
    width A ≤ width (keep A D) + D.card := by
  have hk : Bounded (keep A D) := h.of_subset (filter_subset _ _)
  obtain ⟨E, e, hE⟩ := hk.witness
  have hm : Miss A (E ∪ D) := by
    intro S hS sub
    exact hE S (mem_keep.mpr ⟨hS, subset_trans subset_union_right sub⟩)
      (subset_trans subset_union_left sub)
  exact hm.width_le.trans ((card_union_le E D).trans_eq (by rw [e]))


/-- In a finite coloring the loss factor on one class is at most the number
of colors. A missing requirement for each class would combine to a missing
requirement for the whole family. -/
theorem color_slice (h : Bounded A) {C : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C] (color : Finset W → C) :
    ∃ c, width A ≤ Fintype.card C * width (A.filter fun S => color S = c) := by
  let B (c : C) := A.filter fun S => color S = c
  have hB (c : C) : Bounded (B c) := h.of_subset (filter_subset _ _)
  choose D e miss using fun c => (hB c).witness
  let U := univ.biUnion D
  have hu : Miss A U := by
    intro S hS sub
    apply miss (color S) S (mem_filter.mpr ⟨hS,rfl⟩)
    intro w hw
    exact sub (mem_biUnion.mpr ⟨color S, mem_univ _, hw⟩)
  obtain ⟨c,-,hi⟩ := exists_max_image (univ : Finset C) (fun d => (D d).card) univ_nonempty
  have bound : U.card ≤ (univ : Finset C).card * (D c).card :=
    card_biUnion_le_card_mul univ D (D c).card hi
  refine ⟨c, ?_⟩
  simpa only [e, card_univ] using hu.width_le.trans bound

end Norm


section Game
variable {W : Type*} [DecidableEq W] {A : Finset (Finset W)}

/-- At the designated level either Avoid can restrict to an entirely losing
family of norm at least q, or Hit can force the outcome by a requirement
of size strictly smaller than q, with the displayed bound on norm loss. -/
theorem equal_level (ha : Bounded A) (hit : Finset W → Prop)
    (q : ℕ) (hq : q ≤ width A) :
    (∃ B ⊆ A, q ≤ width B ∧ ∀ S ∈ B, ¬hit S) ∨
    (∃ D : Finset W, D.card < q ∧ (keep A D).Nonempty ∧
      width A ≤ width (keep A D) + D.card ∧ ∀ S ∈ keep A D, hit S) := by
  classical
  let L := A.filter fun S => ¬hit S
  by_cases h : q ≤ width L
  · exact Or.inl ⟨L, filter_subset _ _, h, fun _ hs => (mem_filter.mp hs).2⟩
  right
  have hb : Bounded L := ha.of_subset (filter_subset _ _)
  obtain ⟨D, e, hm⟩ := hb.witness
  have hd : D.card < q := by omega
  obtain ⟨S, hS, sub⟩ := realize (hd.trans_le hq)
  refine ⟨D, hd, ⟨S, mem_keep.mpr ⟨hS, sub⟩⟩, width_keep ha D, ?_⟩
  intro T hT
  obtain ⟨ht, dt⟩ := mem_keep.mp hT
  by_contra miss
  exact hm T (mem_filter.mpr ⟨ht, miss⟩) dt

/-- At later levels either Hit has a subfamily of norm above the requirement
budget, or Avoid can impose at most b words excluding all winning options. -/
theorem later_level (ha : Bounded A) (hit : Finset W → Prop)
    (b : ℕ) (hb : b < width A) :
    (∃ B ⊆ A, b < width B ∧ ∀ S ∈ B, hit S) ∨
    (∃ D : Finset W, D.card ≤ b ∧ (keep A D).Nonempty ∧
      width A ≤ width (keep A D) + D.card ∧ ∀ S ∈ keep A D, ¬hit S) := by
  classical
  simpa only [not_not, Nat.succ_le_iff, Nat.lt_succ_iff] using
    equal_level ha (fun S => ¬hit S) (b + 1) hb

/-- At one fixed history impose all earlier winning requirements on the
current legal subfamily. The requirements can be indexed by any finite set.
This includes the extra words used to separate a new batch. -/
theorem simultaneous {ι : Type*} (ha : Bounded A) {B : Finset (Finset W)}
    (sub : B ⊆ A) (s : Finset ι) (D : ι → Finset W)
    (budget : ∑ i ∈ s, (D i).card < width B) :
    ∃ C ⊆ B, C.Nonempty ∧ width B ≤ width C + ∑ i ∈ s, (D i).card ∧
      (∀ S ∈ C, ∀ i ∈ s, D i ⊆ S) ∧
      (∀ S ∈ B, (∀ i ∈ s, D i ⊆ S) → S ∈ C) := by
  let U := s.biUnion D
  have cost : U.card ≤ ∑ i ∈ s, (D i).card := card_biUnion_le
  obtain ⟨S, hS, uS⟩ := realize (cost.trans_lt budget)
  refine ⟨keep B U, filter_subset _ _, ⟨S, mem_keep.mpr ⟨hS, uS⟩⟩,
    (width_keep (ha.of_subset sub) U).trans (Nat.add_le_add_left cost _), ?_, ?_⟩
  · intro T ht i hi w hw
    exact (mem_keep.mp ht).2 (mem_biUnion.mpr ⟨i, hi, hw⟩)
  · intro T ht h
    refine mem_keep.mpr ⟨ht, ?_⟩
    intro w hw
    obtain ⟨i, hi, wi⟩ := mem_biUnion.mp hw
    exact h i hi wi

end Game

section Batches

/-- The order on the two different batches allows an encoding by two
elements of Fin J, using the left endpoint and the right endpoint minus one. -/
private theorem repeated {J : ℕ} (f : Fin (J + 1) → Fin J) :
    ∃ i j : Fin J, i.castSucc < j.succ ∧ f i.castSucc = f j.succ := by
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have aux (a b : Fin (J + 1)) (h : a < b) (he : f a = f b) :
      ∃ i j : Fin J, i.castSucc < j.succ ∧ f i.castSucc = f j.succ := by
    let i : Fin J := ⟨a.val, by omega⟩
    let j : Fin J := ⟨b.val-1, by omega⟩
    have si : i.castSucc = a := Fin.ext rfl
    have sj : j.succ = b := by
      apply Fin.ext
      change b.val-1+1 = b.val
      omega
    exact ⟨i,j, by rw [si,sj]; exact h, by rw [si,sj]; exact he⟩
  rcases ne.lt_or_gt with h | h
  · exact aux u v h e
  · exact aux v u h e.symm

/-- If each parameter registers a hit in each of J+1 batches, then one
bucket and two paths in distinct batches witness simultaneous double hits
on more than K parameters whenever there are more than J³ H² K parameters.
The relation is arbitrary. Different parameters may choose different paths. -/
theorem batch_pigeonhole {J H K : ℕ} {Y : Type*} (Y₀ : Finset Y)
    (hit : Y → Fin (J+1) → Fin H → Fin J → Prop)
    (all : ∀ y ∈ Y₀, ∀ b, ∃ p m, hit y b p m)
    (many : J^3 * H^2 * K < Y₀.card) :
    ∃ (i j : Fin (J+1)) (p q : Fin H) (m : Fin J) (Z : Finset Y),
      i < j ∧ Z ⊆ Y₀ ∧ K < Z.card ∧ ∀ y ∈ Z, hit y i p m ∧ hit y j q m := by
  classical
  let Tag := Fin J × Fin J × Fin H × Fin H × Fin J
  let wins (y : Y) (t : Tag) :=
    t.1.castSucc < t.2.1.succ ∧ hit y t.1.castSucc t.2.2.1 t.2.2.2.2 ∧
    hit y t.2.1.succ t.2.2.2.1 t.2.2.2.2
  have hx (y : ↥Y₀) : ∃ t, wins y t := by
    choose p m hp using all y y.property
    obtain ⟨i,j,hij,e⟩ := repeated m
    exact ⟨(i,j,p i.castSucc,p j.succ,m i.castSucc), hij, hp _,
      by rw [e]; exact hp _⟩
  choose tag good using hx
  have big : ∃ t : Tag, K < (univ.filter fun y : ↥Y₀ => tag y = t).card := by
    by_contra! h
    have hcard : Fintype.card Tag = J^3 * H^2 := by
      simp only [Tag, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, one_mul]
      ac_rfl
    have count := sum_card_fiberwise_eq_card_filter univ univ tag
    have small := (Finset.sum_le_sum (s := (univ : Finset Tag))
      (g := fun _ => K) (f := fun t => (univ.filter fun y : ↥Y₀ => tag y = t).card)
      fun t _ => h t)
    rw [count] at small
    simp [hcard] at small
    omega
  obtain ⟨t, ht⟩ := big
  let S := (univ.filter fun y : ↥Y₀ => tag y = t)
  have hs (y : ↥Y₀) (hy : y ∈ S) : wins y t :=
    (mem_filter.mp hy).2 ▸ good y
  obtain ⟨w, hw⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le K) ht)
  refine ⟨t.1.castSucc,t.2.1.succ,t.2.2.1,t.2.2.2.1,t.2.2.2.2,S.image Subtype.val,
    (hs w hw).1, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,-,rfl⟩ := mem_image.mp hy
    exact z.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    exact ht
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hs z hz).2


/-- The version used on successful selections, which may be indexed even
when several selections stand for the same parameter. No separation of
paths within a single batch is assumed. -/
theorem epoch_bound {X Y : Type*} {J H K : ℕ} (indices : Finset Y)
    (value : Fin (J+1) → Fin H → X) (far : X → X → Prop)
    (separated : ∀ i j p q, i < j → far (value i p) (value j q))
    (hit : Y → X → Fin J → Prop)
    (registered : ∀ y ∈ indices, ∀ b, ∃ p m, hit y (value b p) m)
    (sparse : ∀ x x' m, far x x' → ∀ Z ⊆ indices,
      (∀ y ∈ Z, hit y x m ∧ hit y x' m) → Z.card ≤ K) :
    indices.card ≤ J^3 * H^2 * K := by
  by_contra! h
  obtain ⟨i,j,p,q,m,Z,lt,sub,big,hh⟩ :=
    batch_pigeonhole indices (fun y b p m => hit y (value b p) m) registered h
  exact big.not_ge (sparse _ _ m (separated i j p q lt) Z sub hh)

/-- The deterministic exception count. The double-hit relation may already
include enlargement of a parameter cell and rounding of the tested pair.
The integer factors c,d encode a rational threshold c/d without division. -/
theorem exception_bound {P Y : Type*} (pairs : Finset P) (cells : Finset Y)
    (I : pairs.Nonempty) (two : Y → P → Prop) [∀ y p, Decidable (two y p)] {c d B : ℕ}
    (few : ∀ p ∈ pairs, (cells.filter (fun y => two y p)).card ≤ B)
    (heavy : ∀ y ∈ cells, c * pairs.card ≤ d * (pairs.filter (two y)).card) :
    c * cells.card ≤ d * B := by
  have double : ∑ y ∈ cells, (pairs.filter (two y)).card =
      ∑ p ∈ pairs, (cells.filter (fun y => two y p)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr I)
  calc
    c * cells.card * pairs.card = ∑ _ ∈ cells, c * pairs.card := by
      rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm c, Nat.mul_assoc]
    _ ≤ ∑ y ∈ cells, d * (pairs.filter (two y)).card := sum_le_sum heavy
    _ = d * ∑ p ∈ pairs, (cells.filter (fun y => two y p)).card := by
      rw [← mul_sum, double]
    _ ≤ d * ∑ _ ∈ pairs, B := Nat.mul_le_mul_left d (sum_le_sum few)
    _ = d * B * pairs.card := by
      rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm pairs.card, Nat.mul_assoc]

end Batches

#print axioms width_empty
#print axioms width_mono
#print axioms width_keep
#print axioms realize
#print axioms exception_bound
#print axioms color_slice
#print axioms epoch_bound
#print axioms full_width
#print axioms width_union
#print axioms equal_level
#print axioms later_level
#print axioms simultaneous
#print axioms batch_pigeonhole

end Erdos1154

