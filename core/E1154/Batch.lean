module

public import E1154.Arena

/-!
# Realizing the batches of Section 4

The same continuation at the high moves can serve every successful
selection. The selections may each prescribe different low moves, and
low moves need not precede the high moves. A finite coding hypothesis
for the low choices bounds the size of the batch.
-/

@[expose] public section

namespace Erdos1154.Arena
open Finset

variable {I X Y W : Type*} {r : I → I → Prop} {A : Offers I X}
    {J H K : ℕ}

/-- A deterministic rule depending on finitely many earlier choices
has a unique outcome at the high moves after the low moves are fixed. -/
theorem determine (wf : WellFounded r) (low : I → Prop) (next : I → (I → X) → X)
    (past : ∀ i, ¬ low i → Based r i (next i)) (x y : I → X)
    (same : ∀ i, low i → x i = y i)
    (hx : ∀ i, ¬ low i → x i = next i x)
    (hy : ∀ i, ¬ low i → y i = next i y) : x = y := by
  funext i
  induction i using wf.induction with
  | h i ih =>
    by_cases h : low i
    · exact same i h
    · exact ((hx i h).trans ((past i h).eq ih)).trans (hy i h).symm

/-- Compress any nonempty family of outcomes into a list of length H,
repeating a designated outcome at unused indices. -/
theorem compress (w : Y) (f : Y → X) (label : Y → Fin H)
    (determined : ∀ y z, label y = label z → f y = f z) :
    ∃ b : Fin H → X, (∀ i, ∃ y, b i = f y) ∧ ∀ y, b (label y) = f y := by
  classical
  have pick : ∀ i, ∃ y, (∃ z, label z = i) → label y = i := by
    intro i
    by_cases h : ∃ z, label z = i
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨w, fun hz => (h hz).elim⟩
  choose select hs using pick
  exact ⟨fun i => f (select i), fun i => ⟨_, rfl⟩, fun y =>
    determined _ _ (hs _ ⟨y, rfl⟩)⟩

/-- Choose one legal branch per recorded success, with all high moves
fixed uniformly across the successes. -/
theorem shared_continuation [Inhabited X] (wf : WellFounded r) (low : I → Prop)
    (w : Y) (localA : ∀ i, Based r i (A i)) (ne : ∀ i x, (A i x).Nonempty)
    (code : (I → X) → Fin H)
    (inj : ∀ x y, Run A x → Run A y → code x = code y → ∀ i, low i → x i = y i)
    (policy : Y → I → (I → X) → X)
    (past : ∀ y i, low i → Based r i (policy y i))
    (ok : ∀ y i x, low i → policy y i x ∈ A i x) :
    ∃ b : Fin H → I → X, (∀ p, Run A (b p)) ∧ ∀ y, ∃ p,
      ∀ i, low i → b p i = policy y i (b p) := by
  classical
  have pick : ∀ i, ∃ f : Finset X → X, ∀ x, f (A i x) ∈ A i x := by
    intro i
    exact ⟨fun s => if h : s.Nonempty then h.choose else default, fun x => by
      simp only [dite_eq_left (ne i x)]
      exact (ne i x).choose_spec⟩
  choose sel hsel using pick
  let next := fun i x => sel i (A i x)
  have pastN : ∀ i, ¬ low i → Based r i (next i) := by
    intro i _
    obtain ⟨s, hs, he⟩ := localA i
    exact ⟨s, hs, fun x y h => congrArg (sel i) (he x y h)⟩
  have act : ∀ y, ∃ x, Run A x ∧ (∀ i, low i → x i = policy y i x) ∧
      ∀ i, ¬ low i → x i = next i x := by
    intro y
    let B : Offers I X := fun i x => {if low i then policy y i x else next i x}
    have localB : ∀ i, Based r i (B i) := by
      intro i
      by_cases hl : low i
      · obtain ⟨s, hs, he⟩ := past y i hl
        exact ⟨s, hs, fun x z h => by simp [B, hl, he x z h]⟩
      · obtain ⟨s, hs, he⟩ := pastN i hl
        exact ⟨s, hs, fun x z h => by simp [B, hl, he x z h]⟩
    obtain ⟨x, hx⟩ := run_exists wf localB (fun _ _ => singleton_nonempty _)
    have h : ∀ i, x i = if low i then policy y i x else next i x :=
      fun i => mem_singleton.mp (hx i)
    refine ⟨x, ?_, fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
    intro i
    rw [h i]
    split
    · exact ok y i x ‹low i›
    · exact hsel i x
  choose f hf using act
  have unique : ∀ y z, code (f y) = code (f z) → f y = f z := by
    intro y z he
    exact determine wf low next pastN (f y) (f z) (inj _ _ (hf y).1 (hf z).1 he)
      (hf y).2.2 (hf z).2.2
  obtain ⟨b, hb, repr⟩ := compress w f (fun y => code (f y)) unique
  refine ⟨b, ?_, fun y => ⟨code (f y), ?_⟩⟩
  · intro p
    obtain ⟨y, hy⟩ := hb p
    rw [hy]
    exact (hf y).1
  · rw [show b (code (f y)) = f y from repr y]
    exact (hf y).2.1

/-- The order on the selected batches has no relationship with the
move order. Each new batch is required to avoid all preceding batches. -/
theorem grow_batches (good : (Fin H → X) → Prop) (far : X → X → Prop)
    (fresh : ∀ n ≤ J, ∀ b : ℕ → Fin H → X, (∀ i < n, good (b i)) →
      ∃ c, good c ∧ ∀ i < n, ∀ p q, far (b i p) (c q))
    (start : Fin H → X) :
    ∃ b : Fin (J+1) → Fin H → X,
    (∀ i, good (b i)) ∧ ∀ i j p q, i < j → far (b i p) (b j q) := by
  have K : ∀ m ≤ J+1, ∃ b : ℕ → Fin H → X, (∀ i < m, good (b i)) ∧
      ∀ i j p q, i < j → j < m → far (b i p) (b j q) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨fun _ => start, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨b, hb, hsep⟩ := ih (by omega)
      obtain ⟨c, hc, hfar⟩ := fresh m (by omega) b hb
      refine ⟨fun j => if j = m then c else b j, ?_, ?_⟩
      · intro i hi
        change good (if i = m then c else b i)
        split
        · exact hc
        · exact hb i (by omega)
      · intro i j p q hij hj
        have hne : i ≠ m := by omega
        by_cases he : j = m
        · simpa [he, hne] using hfar i (by omega) p q
        · simpa [he, hne] using hsep i j p q hij (by omega)
  obtain ⟨b, hb, hs⟩ := K (J+1) le_rfl
  exact ⟨fun i => b i.val, fun i => hb _ i.isLt,
    fun i j p q he => hs _ _ p q he j.isLt⟩

/-- Abstract epoch bound derived from one fresh-batch extension rule.
This is the counting conclusion using K as the permitted multiplicity. -/
theorem epoch_of_fresh (Y₀ : Finset Y) (good : (Fin H → X) → Prop)
    (far : X → X → Prop) (hit : Y → X → Fin J → Prop)
    (fresh : ∀ n ≤ J, ∀ b : ℕ → Fin H → X, (∀ i < n, good (b i)) →
      ∃ c, good c ∧ ∀ i < n, ∀ p q, far (b i p) (c q))
    (start : Fin H → X)
    (won : ∀ c, good c → ∀ y ∈ Y₀, ∃ p m, hit y (c p) m)
    (sparse : ∀ x x' m, far x x' → ∀ Z ⊆ Y₀,
      (∀ y ∈ Z, hit y x m ∧ hit y x' m) → Z.card ≤ K) :
    Y₀.card ≤ J^3 * H^2 * K := by
  obtain ⟨b, hb, hs⟩ := grow_batches good far fresh start
  exact epoch_bound Y₀ b far hs hit (fun y hy i => won _ (hb i) y hy) sparse

/-- The batch argument, with the slalom coordinate made explicit.
A is the surviving table *after* enforcing the union of the recorded
requirements at the current level. The hypotheses on these tables and
the sparsity of simultaneous hits are inputs to this theorem. The low
moves can be interspersed with the high ones in an arbitrary order. -/
theorem slalom_epoch (wf : WellFounded r) (A : Offers I (Finset W))
    (localA : ∀ i, Based r i (A i)) (ne : ∀ i x, (A i x).Nonempty)
    (low : I → Prop) (Y₀ : Finset Y)
    (code : (I → Finset W) → Fin H)
    (inj : ∀ x y, Run A x → Run A y → code x = code y → ∀ i, low i → x i = y i)
    (anchor : I) (high : ¬ low anchor)
    (widthA : ∀ x, 3 * J * H < width (A anchor x))
    (word : (I → Finset W) → W) (block : W → Finset W)
    (size : ∀ w, (block w).card ≤ 3) (excluded : ∀ x, Run A x → word x ∉ x anchor)
    (policy : ↥Y₀ → I → (I → Finset W) → Finset W)
    (past : ∀ y i, low i → Based r i (policy y i))
    (ok : ∀ y i x, low i → policy y i x ∈ A i x)
    (hit : Y → (I → Finset W) → Fin J → Prop)
    (won : ∀ y x, Run A x → (∀ i, low i → x i = policy y i x) → ∃ m, hit y.val x m)
    (sparse : ∀ x x' m, word x' ∉ block (word x) → ∀ Z ⊆ Y₀,
      (∀ y ∈ Z, hit y x m ∧ hit y x' m) → Z.card ≤ K) :
    Y₀.card ≤ J^3 * H^2 * K := by
  classical
  by_cases hn : Y₀.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _
  obtain ⟨y₀, hy₀⟩ := hn
  let good := fun c : Fin H → I → Finset W => ∀ y ∈ Y₀, ∃ p m, hit y (c p) m
  let far := fun x x' => word x' ∉ block (word x)
  apply epoch_of_fresh Y₀ good far hit _ (fun _ _ => ∅) (fun _ h => h) sparse
  intro n hn b _
  let tokens := fun z : Fin n × Fin H => block (word (b z.1.val z.2))
  let D := univ.biUnion tokens
  have hD : D.card ≤ 3*J*H := by
    calc
      _ ≤ ∑ z : Fin n × Fin H, (tokens z).card := card_biUnion_le
      _ ≤ ∑ _z : Fin n × Fin H, 3 := sum_le_sum (fun z _ => size _)
      _ = 3*n*H := by simp; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
  let B : Offers I (Finset W) := fun i x =>
    if i = anchor then keep (A i x) D else A i x
  have sub : ∀ i x, B i x ⊆ A i x := by
    intro i x a ha
    by_cases h : i = anchor
    · exact (mem_keep.mp (by simpa [B, h] using ha : a ∈ keep (A i x) D)).1
    · simpa [B, h] using ha
  have run : ∀ x, Run B x → Run A x := fun x hx i => sub i x (hx i)
  have localB : ∀ i, Based r i (B i) := by
    intro i
    obtain ⟨s, hs, he⟩ := localA i
    refine ⟨s, hs, fun x y h => ?_⟩
    simp only [B, he x y h]
  have neB : ∀ i x, (B i x).Nonempty := by
    intro i x
    by_cases h : i = anchor
    · subst i
      obtain ⟨a, ha, he⟩ := realize (hD.trans_lt (widthA x))
      exact ⟨a, by simpa [B] using And.intro ha he⟩
    · simpa [B, h] using ne i x
  have useB : ∀ y i x, low i → policy y i x ∈ B i x := by
    intro y i x hl
    have h : i ≠ anchor := by rintro rfl; exact high hl
    simpa [B, h] using ok y i x hl
  obtain ⟨c, hc, see⟩ := shared_continuation wf low (⟨y₀, hy₀⟩ : ↥Y₀) localB neB
    code (fun x z hx hz => inj x z (run x hx) (run z hz)) policy past useB
  refine ⟨c, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp⟩ := see ⟨y, hy⟩
    exact ⟨p, won ⟨y, hy⟩ (c p) (run _ (hc p)) hp⟩
  · intro i hi p q h
    have ht : c q anchor ∈ keep (A anchor (c q)) D := by
      simpa only [B, ite_true] using hc q anchor
    apply excluded (c q) (run _ (hc q))
    exact (mem_keep.mp ht).2 (mem_biUnion.mpr ⟨(⟨i,hi⟩,p), mem_univ _, h⟩)

#print axioms determine
#print axioms compress
#print axioms shared_continuation
#print axioms grow_batches
#print axioms epoch_of_fresh
#print axioms slalom_epoch

end Erdos1154.Arena

