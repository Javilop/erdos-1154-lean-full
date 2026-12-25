module

public import E1154.Epoch

/-!
# Successes, restarts and cumulative thinning

The schedule can be arbitrary. The time stamp of an event distinguishes
two selections of the same parameter. An epoch for index j is identified
by the number of earlier successes at strictly smaller indices.
-/

@[expose] public section

namespace Erdos1154.Arena
open Finset

abbrev Log := ℕ → Option ℕ

def Before (f : Log) (j t : ℕ) : Prop := ∃ i < j, f t = some i

noncomputable def lower (f : Log) (j n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (Before f j)

theorem mem_lower {f : Log} {j n t : ℕ} :
    t ∈ lower f j n ↔ t < n ∧ Before f j t := by
  classical
  simp [lower]

noncomputable def epoch (f : Log) (j n a : ℕ) : Finset ℕ :=
  (range n).filter fun t => f t = some j ∧ (lower f j t).card = a

theorem mem_epoch {f : Log} {j n a t : ℕ} :
    t ∈ epoch f j n a ↔ t < n ∧ f t = some j ∧ (lower f j t).card = a := by
  simp [epoch]

theorem lower_mono (f : Log) (j : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    lower f j m ⊆ lower f j n := by
  intro t ht
  exact mem_lower.mpr ⟨lt_of_lt_of_le (mem_lower.mp ht).1 hmn, (mem_lower.mp ht).2⟩

open scoped Classical in
theorem lower_step (f : Log) (j n : ℕ) :
    (lower f j (n+1)).card =
      if _h : Before f j n then (lower f j n).card + 1 else (lower f j n).card := by
  classical
  split
  next h =>
    have e : lower f j (n+1) = insert n (lower f j n) := by
      ext t
      simp only [mem_lower, mem_insert]
      by_cases hn : t = n
      · simp [hn, h]
      · simp [hn, show (t < n+1) ↔ t < n by omega]
    rw [e, card_insert_of_notMem (by simp [mem_lower])]
  next h =>
    congr 1
    ext t
    by_cases hn : t = n
    · simp [hn, mem_lower, h]
    · simp [mem_lower, show (t < n+1) ↔ t < n by omega]

/-- At most one new epoch at j for each earlier success. -/
theorem per_level {f : Log} {j n c : ℕ}
    (cap : ∀ a, (epoch f j n a).card ≤ c) :
    (lower f (j+1) n).card + 1 ≤ ((lower f j n).card + 1) * (1+c) := by
  let L := lower f j n
  let S := range (L.card + 1)
  have sub : lower f (j+1) n ⊆ L ∪ S.biUnion (epoch f j n) := by
    intro t ht
    obtain ⟨htn, i, hi, he⟩ := mem_lower.mp ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | rfl
    · exact mem_union_left _ (mem_lower.mpr ⟨htn, i, hij, he⟩)
    · have h := card_le_card (lower_mono f i htn.le)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨_, mem_range.mpr (Nat.lt_succ_of_le h), mem_epoch.mpr ⟨htn, he, rfl⟩⟩)
  have h : (lower f (j+1) n).card ≤ L.card + (L.card+1)*c := calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ L.card + ∑ a ∈ S, (epoch f j n a).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ L.card + ∑ _ ∈ S, c := Nat.add_le_add_left (sum_le_sum fun a _ => cap a) _
    _ = _ := by simp [S]
  rw [Nat.mul_add, Nat.mul_one]
  change _ ≤ (L.card + 1) + (L.card + 1)*c
  omega

/-- Enough to prove the cap at level j under the budget *for j*.
Thus the induction does not assume the width bound at later levels. -/
def Within (f : Log) (C : ℕ → ℕ) : Prop :=
  ∀ j n, (lower f j n).card + 1 ≤ ∏ i ∈ range j, (1+C i) →
    ∀ a, (epoch f j n a).card ≤ C j

theorem cumulative {f : Log} {C : ℕ → ℕ} (cap : Within f C) (k n : ℕ) :
    (lower f k n).card + 1 ≤ ∏ i ∈ range k, (1+C i) := by
  induction k with
  | zero =>
    have h : lower f 0 n = ∅ := by ext; simp [mem_lower, Before]
    simp [h]
  | succ k ih =>
    rw [prod_range_succ]
    exact (per_level (cap k n ih)).trans (Nat.mul_le_mul_right _ ih)

theorem stabilizes {f : Log} {C : ℕ → ℕ} (cap : Within f C) (k : ℕ) :
    ∃ n, ∀ t ≥ n, ¬ Before f k t := by
  by_contra! h
  have large : ∀ m : ℕ, ∃ t, m ≤ (lower f k t).card := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨t, hnt, he⟩ := h n
      refine ⟨t+1, ?_⟩
      rw [lower_step, dite_eq_left he]
      exact Nat.succ_le_succ (hn.trans (card_le_card (lower_mono f k hnt)))
  obtain ⟨t, ht⟩ := large (∏ i ∈ range k, (1+C i))
  have := cumulative cap k t
  omega

theorem cost_bound {f : Log} {C : ℕ → ℕ} (cap : Within f C) (k n : ℕ)
    (w : ℕ → ℕ) (q : ℕ) (hq : 0 < q)
    (same : ∀ t, ¬ Before f k t → w t ≤ w (t+1))
    (loss : ∀ t, Before f k t → w t ≤ q * w (t+1)) :
    w 0 ≤ q ^ ((∏ i ∈ range k, (1+C i)) - 1) * w n := by
  have h : w 0 ≤ q ^ (lower f k n).card * w n := by
    induction n with
    | zero => simp [lower]
    | succ n ih =>
      apply ih.trans
      rw [lower_step]
      split
      next he =>
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (loss n he)
      next he => exact Nat.mul_le_mul_left _ (same n he)
  apply h.trans
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right hq (by have := cumulative cap k n; omega)

/-- Finite closures for the final tables can be used *at a visit*
to any given group, with no change to the tables on the closure and
no further selections at this or any smaller index. The size of the
closure need not be bounded before stabilization. -/
theorem stable_visit {I X : Type*} {r : I → I → Prop} (wf : WellFounded r)
    {f : Log} {C : ℕ → ℕ} (cap : Within f C) (k : I → ℕ)
    (A : ℕ → Offers I X) (past : ∀ t i, Based r i (A t i))
    (change : ∀ t i, ¬ Before f (k i) t → A (t+1) i = A t i)
    (visit : ℕ → ℕ) (often : ∀ j n, ∃ t ≥ n, visit t = j) :
    ∃ B : Offers I X, (∀ i, Based r i (B i)) ∧
      ∀ j (S : Finset I) (n : ℕ), ∃ t ≥ n, visit t = j ∧
        (∀ u ≥ t, ¬ Before f (j+1) u) ∧ ∃ U : Finset I, S ⊆ U ∧
          (∀ i ∈ U, ∀ u ≥ t, A u i = B i) ∧
          (∀ i ∈ U, ∀ x y, (∀ a ∈ U, x a = y a) → B i x = B i y) := by
  classical
  choose stop hs using stabilizes cap
  let B : Offers I X := fun i => A (stop (k i)) i
  have hb : ∀ i, Based r i (B i) := fun i => past _ _
  have settle : ∀ i u, stop (k i) ≤ u → A u i = B i := by
    intro i u h
    induction u, h using Nat.le_induction with
    | base => rfl
    | succ u hu ih => exact (change u i (hs _ _ hu)).trans ih
  refine ⟨B, hb, ?_⟩
  intro j S n
  unfold Based at hb
  choose p hp htest using hb
  obtain ⟨U, hU, hclosed⟩ := finite_closure wf p hp S
  let M := U.sup fun i => stop (k i)
  obtain ⟨t, ht, htj⟩ := often j (n + stop (j+1) + M)
  refine ⟨t, by omega, htj, fun u hu => hs _ u (by omega), U, hU, ?_, ?_⟩
  · intro i hi u hu
    have hm : stop (k i) ≤ M := le_sup (f := fun i => stop (k i)) hi
    exact settle i u (by omega)
  · intro i hi x y hxy
    exact htest i x y (fun a ha => hxy a (hclosed i hi ha))

#print axioms per_level
#print axioms cumulative
#print axioms stabilizes
#print axioms cost_bound
#print axioms stable_visit

end Erdos1154.Arena

