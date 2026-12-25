module

public import E1154.FiniteCore

/-!
# Locally determined choices, paths and simultaneous avoidance

This file separates the order of moves from their integer levels.
The order may be any well-founded relation. Applications in the paper
use the lexicographic order, coordinate first, even if a later move has
a smaller level. A table below is total on assignments, extending its
legal-history values arbitrarily on malformed arguments. No path is
required to satisfy the instructions of a losing history.
-/

@[expose] public section

namespace Erdos1154.Arena
open Finset

abbrev Offers (I X : Type*) := I → (I → X) → Finset X

variable {I X Y : Type*} {r : I → I → Prop} {A : Offers I X}

/-- A table depends only on finitely many strictly preceding moves. -/
def Based (r : I → I → Prop) (i : I) (f : (I → X) → Y) : Prop :=
  ∃ S : Finset I, (∀ j ∈ S, r j i) ∧
    ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

def Run (A : Offers I X) (x : I → X) : Prop := ∀ i, x i ∈ A i x

theorem Based.eq {i : I} {f : (I → X) → Y} (h : Based r i f)
    {x y : I → X} (hxy : ∀ j, r j i → x j = y j) : f x = f y := by
  obtain ⟨_, hs, he⟩ := h
  exact he x y (fun j hj => hxy j (hs j hj))

/-- Closure of any finite collection of moves under finite lists of
dependencies is contained in another finite collection. -/
theorem finite_closure (wf : WellFounded r) (P : I → Finset I)
    (earlier : ∀ i, ∀ j ∈ P i, r j i) (s : Finset I) :
    ∃ t : Finset I, s ⊆ t ∧ ∀ i ∈ t, P i ⊆ t := by
  classical
  have one : ∀ i, ∃ t : Finset I, i ∈ t ∧ ∀ j ∈ t, P j ⊆ t := by
    intro i
    induction i using wf.induction with
    | h i ih =>
      have all : ∀ j, ∃ t : Finset I, j ∈ P i → j ∈ t ∧ ∀ k ∈ t, P k ⊆ t := by
        intro j
        by_cases hj : j ∈ P i
        · obtain ⟨u, hu⟩ := ih j (earlier _ _ hj)
          exact ⟨u, fun _ => hu⟩
        · exact ⟨∅, fun bad => (hj bad).elim⟩
      choose F hF using all
      refine ⟨insert i ((P i).biUnion F), mem_insert_self _ _, ?_⟩
      intro j hj k hk
      apply mem_insert_of_mem
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_biUnion.mpr ⟨k, hk, (hF k hk).1⟩
      · obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hj
        exact mem_biUnion.mpr ⟨a, ha, (hF a ha).2 _ hab hk⟩
  choose F hF using one
  refine ⟨s.biUnion F, fun i hi => mem_biUnion.mpr ⟨i, hi, (hF i).1⟩, ?_⟩
  intro i hi j hj
  obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨a, ha, (hF a).2 _ hab hj⟩

/-- Extend choices fixed in advance. The prescribed choices must be
legal independently of the values outside the prescribed set. In
particular this holds for a legal assignment on a closed set of moves. -/
theorem extend (wf : WellFounded r) (localA : ∀ i, Based r i (A i))
    (ne : ∀ i x, (A i x).Nonempty) (s : Set I) (z : I → X)
    (ok : ∀ i ∈ s, ∀ y, (∀ j ∈ s, z j = y j) → z i ∈ A i y) :
    ∃ x, Run A x ∧ ∀ i ∈ s, z i = x i := by
  classical
  choose sel hsel using ne
  let step (i : I) (f : ∀ j, r j i → X) := if i ∈ s then z i
    else sel i (fun j => if h : r j i then f j h else z j)
  let x := wf.fix step
  have fix : ∀ i, x i = step i (fun j _ => x j) := by
    intro i
    exact wf.fix_eq step i
  have eqn : ∀ i ∈ s, z i = x i := by
    intro i hi
    rw [fix]
    simp [step, hi]
  refine ⟨x, fun i => ?_, eqn⟩
  by_cases hi : i ∈ s
  · rw [← eqn i hi]
    exact ok i hi x eqn
  · let y : I → X := fun j => if r j i then x j else z j
    have same : A i x = A i y := (localA i).eq fun j hj => by simp [y, hj]
    rw [same, fix]
    simpa [step, hi, y] using hsel i y

theorem run_exists [Inhabited X] (wf : WellFounded r) (localA : ∀ i, Based r i (A i))
    (ne : ∀ i x, (A i x).Nonempty) : ∃ x, Run A x := by
  obtain ⟨x, h, _⟩ := extend wf localA ne ∅ (fun _ => default) (by simp)
  exact ⟨x, h⟩

variable {W : Type*}

noncomputable def common (B : Finset (Finset W)) (k : ℕ) (D : ℕ → Finset W) : Finset (Finset W) :=
  by classical exact B.filter fun a => ∀ j < k, D j ⊆ a

theorem mem_common {B : Finset (Finset W)} {k : ℕ} {D : ℕ → Finset W} {a : Finset W} :
    a ∈ common B k D ↔ a ∈ B ∧ ∀ j < k, D j ⊆ a := by
  classical
  exact mem_filter

theorem common_cost {B : Finset (Finset W)} (hB : Bounded B)
    (k : ℕ) (D : ℕ → Finset W) :
    width B ≤ width (common B k D) + ∑ j ∈ range k, (D j).card := by
  classical
  have he : common B k D = keep B ((range k).biUnion D) := by
    ext a
    simp [mem_common, mem_keep, Finset.biUnion_subset_iff_forall_subset]
  rw [he]
  exact (width_keep hB _).trans (Nat.add_le_add_left (card_biUnion_le) _)

/-- The total size of k budgets of w/q² is at most w/(2q).
The alternative with all requirements empty includes inactive moves. -/
theorem sum_cost {k q w : ℕ} (D : ℕ → Finset W)
    (hq : 0 < q) (large : 2*k ≤ q ∨ ∀ j < k, D j = ∅)
    (cost : ∀ j < k, (D j).card * q * q ≤ w) :
    2 * q * (∑ j ∈ range k, (D j).card) ≤ w := by
  rcases large with hk | hempty
  · have h : (∑ j ∈ range k, (D j).card) * q * q ≤ k * w := by
      rw [sum_mul, sum_mul]
      simpa using sum_le_sum (s := range k) (fun j hj => cost j (mem_range.mp hj))
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      _ = 2 * ((∑ j ∈ range k, (D j).card) * q * q) := by ac_rfl
      _ ≤ 2 * (k*w) := Nat.mul_le_mul_left _ h
      _ = 2*k*w := (Nat.mul_assoc _ _ _).symm
      _ ≤ q*w := Nat.mul_le_mul_right _ hk
      _ = w*q := Nat.mul_comm _ _
  · have he : ∑ j ∈ range k, (D j).card = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [hempty j (mem_range.mp hj), card_empty]
    simp [he]

/-- At one history, preserve at least a 1/(2q) fraction of the width
by imposing every earlier requirement on the equal-level choice. -/
theorem common_bound {A B : Finset (Finset W)} {k q : ℕ} (D : ℕ → Finset W)
    (hb : Bounded A) (pos : 0 < width A) (sub : B ⊆ A) (ret : width A ≤ q * width B)
    (hq : 0 < q) (large : 2*k ≤ q ∨ ∀ j < k, D j = ∅)
    (cost : ∀ j < k, (D j).card * q * q ≤ width A) :
    (common B k D).Nonempty ∧ width A ≤ 2 * q * width (common B k D) := by
  have hs := sum_cost D hq large cost
  have ht := Nat.mul_le_mul_left (2*q) (common_cost (hb.of_subset sub) k D)
  rw [Nat.mul_add, Nat.mul_assoc 2 q (width B)] at ht
  have hw : width A ≤ 2 * q * width (common B k D) := by omega
  refine ⟨width_pos_nonempty ?_, hw⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hw
  omega

variable {B : Offers I (Finset W)} {k q : I → ℕ}
    {D : ℕ → I → (I → Finset W) → Finset W}

noncomputable def simultaneousTable (B : Offers I (Finset W)) (k : I → ℕ)
    (D : ℕ → I → (I → Finset W) → Finset W) : Offers I (Finset W) :=
  fun i x => common (B i x) (k i) (fun j => D j i x)

/-- Only finitely many earlier dependencies are used for each new move. -/
theorem based_common (i : I) (hb : Based r i (B i))
    (hd : ∀ j, Based r i (D j i)) : Based r i (simultaneousTable B k D i) := by
  classical
  obtain ⟨S, hs, he⟩ := hb
  unfold Based at hd
  choose F hf hf' using hd
  refine ⟨S ∪ (range (k i)).biUnion F, ?_, ?_⟩
  · intro j hj
    rcases mem_union.mp hj with h | h
    · exact hs j h
    · obtain ⟨u, _, hu⟩ := mem_biUnion.mp h
      exact hf u j hu
  · intro x y heq
    have same := he x y (fun j hj => heq j (mem_union_left _ hj))
    have inst : ∀ j < k i, D j i x = D j i y := fun j hj =>
      hf' j x y (fun u hu => heq u (mem_union_right _
        (mem_biUnion.mpr ⟨j, mem_range.mpr hj, hu⟩)))
    ext a
    simp only [simultaneousTable, mem_common, same]
    exact and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun h => by rw [inst j h]

/-- Simultaneous avoidance. The instructions for target j are free at
levels below j, use B at level j, and request a small set of words at
higher levels. Outside the strategy's domain one may choose B = A
and the empty requirement. The existence of the individual winning
instructions is an explicit hypothesis, not a conclusion here. -/
theorem simultaneous_avoidance (wf : WellFounded r) (A : Offers I (Finset W))
    (target : ℕ → (I → Finset W) → Prop)
    (bounds : ∀ i x, Bounded (A i x) ∧ 0 < width (A i x))
    (localB : ∀ i, Based r i (B i)) (localD : ∀ i j, Based r i (D j i))
    (keep : ∀ i x, B i x ⊆ A i x ∧ width (A i x) ≤ q i * width (B i x))
    (scale : ∀ i x, 0 < q i ∧ (2 * k i ≤ q i ∨ ∀ j < k i, D j i x = ∅))
    (cost : ∀ i x, ∀ j < k i, (D j i x).card * q i * q i ≤ width (A i x))
    (win : ∀ j x, Run A x →
      (∀ i, j = k i → x i ∈ B i x) →
      (∀ i, j < k i → D j i x ⊆ x i) → target j x) :
    ∃ C : Offers I (Finset W),
      (∀ i, Based r i (C i)) ∧
      (∀ i x, C i x ⊆ A i x ∧ (C i x).Nonempty ∧
        width (A i x) ≤ 2 * q i * width (C i x)) ∧
      (∃ x, Run C x) ∧ ∀ x, Run C x → ∀ j, target j x := by
  let C := simultaneousTable B k D
  have hc : ∀ i, Based r i (C i) := fun i => based_common i (localB i) (localD i)
  have size : ∀ i x, C i x ⊆ A i x ∧ (C i x).Nonempty ∧
      width (A i x) ≤ 2 * q i * width (C i x) := by
    intro i x
    obtain ⟨hb, hp⟩ := bounds i x
    obtain ⟨hs, he⟩ := keep i x
    obtain ⟨hq, hl⟩ := scale i x
    exact ⟨fun _ h => hs (mem_common.mp h).1,
      common_bound (fun j => D j i x) hb hp hs he hq hl (cost i x)⟩
  refine ⟨C, hc, size, run_exists wf hc (fun i x => (size i x).2.1), ?_⟩
  intro x hx j
  exact win j x (fun i => (size i x).1 (hx i))
    (fun i _ => (mem_common.mp (hx i)).1)
    (fun i h => (mem_common.mp (hx i)).2 j h)

#print axioms finite_closure
#print axioms extend
#print axioms run_exists
#print axioms common_cost
#print axioms sum_cost
#print axioms common_bound
#print axioms based_common
#print axioms simultaneous_avoidance

end Erdos1154.Arena

