import Mathlib
import E1154.Epoch
import E1154.Norm

/-!
# The epoch bound with the norm relative to a finite universe of words

Same statement as `Arena.marked_epoch`, except that the hypothesis
`3JH < width (A anchor x)` (which is unsatisfiable over an infinite word type) is
replaced by the room it provides: every set of at most `3JH` words of the universe
`U` is contained in some option at the anchor. The blocks of neighbouring words lie
in `U`. The proof is that of `Arena.slalom_epoch` with this one change.
-/

open Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

variable {I W Y P : Type*} {r : I → I → Prop} {J H K : ℕ}

theorem slalom_epoch' [DecidableEq W] (wf : WellFounded r) (A : Offers I (Finset W))
    (localA : ∀ i, Based r i (A i)) (ne : ∀ i x, (A i x).Nonempty)
    (low : I → Prop) (Y₀ : Finset Y)
    (code : (I → Finset W) → Fin H)
    (inj : ∀ x y, Run A x → Run A y → code x = code y → ∀ i, low i → x i = y i)
    (anchor : I) (high : ¬ low anchor) (U : Finset W)
    (room : ∀ x (D : Finset W), D.card ≤ 3 * J * H → D ⊆ U → ∃ a ∈ A anchor x, D ⊆ a)
    (word : (I → Finset W) → W) (block : W → Finset W) (blockU : ∀ w, block w ⊆ U)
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
  have hDU : D ⊆ U := biUnion_subset.mpr (fun z _ => blockU _)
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
      obtain ⟨a, ha, he⟩ := room x D hD hDU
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

theorem marked_epoch' [DecidableEq W] (wf : WellFounded r) (A : Offers I (Finset W))
    (localA : ∀ i, Based r i (A i)) (ne : ∀ i x, (A i x).Nonempty)
    (low : I → Prop) (S : Finset ℕ)
    (code : (I → Finset W) → Fin H)
    (inj : ∀ x y, Run A x → Run A y → code x = code y → ∀ i, low i → x i = y i)
    (anchor : I) (high : ¬ low anchor) (U : Finset W)
    (room : ∀ x (D : Finset W), D.card ≤ 3 * J * H → D ⊆ U → ∃ a ∈ A anchor x, D ⊆ a)
    (word : (I → Finset W) → W) (block : W → Finset W) (blockU : ∀ w, block w ⊆ U)
    (size : ∀ w, (block w).card ≤ 3) (excluded : ∀ x, Run A x → word x ∉ x anchor)
    (policy : ↥S → I → (I → Finset W) → Finset W)
    (past : ∀ y i, low i → Based r i (policy y i))
    (ok : ∀ y i x, low i → policy y i x ∈ A i x)
    (hit : ℕ → (I → Finset W) → Fin J → Prop)
    (won : ∀ y x, Run A x → (∀ i, low i → x i = policy y i x) → ∃ m, hit y.val x m)
    (pairs : Fin J → Finset P) (two : Fin J → P → ℕ → Prop) (c d : Fin J → ℕ)
    (marks : ∀ m, Light (pairs m) (two m) (c m) (d m) K S)
    (cost : ∀ m, c m ^ K * (pairs m).card < d m ^ K)
    (mesh : ∀ x x' m, word x' ∉ block (word x) → ∃ a ∈ pairs m, ∀ i ∈ S,
      hit i x m → hit i x' m → two m a i) :
    S.card ≤ J^3 * H^2 * (K - 1) :=
  slalom_epoch' wf A localA ne low S code inj anchor high U room word block blockU
    size excluded policy past ok hit won
    (sparse_of_light S (fun x x' => word x' ∉ block (word x)) hit pairs two c d
      marks cost mesh)

end E1154
