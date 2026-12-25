import E1154.CTM.IterandNorm

/-!
# Lemma `thin` at one coordinate (WP3 for WP2)

The combinatorial core of the paper's Lemma `thin`: a subtree `U ⊆ T` of a condition `T` that
loses, at every node, at most a factor `2^{ε_k}` of the width of the successor family, with
`ε_k = o(B_k)`, is again a condition (`thin_isCond`). The norm of the paper is
`nor_k = capNor c_k B_k wd_k`, so `nor_k ≥ j` says `log₂ wd_k ≥ (1 - 1/j) B_k`; a condition has
`log₂ wd_k / B_k → 1` along the tree, and a loss `o(B_k)` in `log₂ wd_k` keeps this limit.
Quantitatively (`capP_of_loss`): `nor ≥ 2n` before the loss and `2n ε_k ≤ B_k` give `nor ≥ n`
after it. So the rate hypothesis of the first draft is not needed: `IsCond T` already is the
full rate for this norm.

The companion (`prune_isTree`, `succF_prune`): pruning `T` along families `keep s` of allowed
successors gives a tree inside `T` when every surviving node keeps a successor, and its successor
families are those of `T` cut down to `keep s`. `thin_prune` combines both.

The width is the one behind the norm, `wdOf enc k A = wd k (optsIn enc k A)` (the options of
level `k` whose codes lie in `A`), and the norm is `paperNorm enc henc` for any injective coding
(`pNorm` is the instance for topology-by-example's `FilterMiller.code`).

Search record (26 Dec 2026): `paperNorm`, `paperNor`, `capNor`, `le_capNor_iff`, `CapP`
(`IterandNorm`), `IsTree`, `IsCond`, `succF`, `mem_succF` (`IterandTree`), Mathlib's
`List.prefix_iff_eq_take`, `List.take_take`, `Nat.pow_le_pow_iff_left`; no lemma of this kind
in Mathlib or topology-by-example@bc1c08a. New: everything below.
-/

open Finset Erdos1154

namespace E1154.CTM.Iterand

/-- `ε_k = o(B_k)`: for every `n`, eventually `n ε_k ≤ B_k`. -/
def LittleOB (ε : ℕ → ℕ) : Prop := ∀ n, ∃ K, ∀ k, K ≤ k → n * ε k ≤ Bk k

/-- The width behind the norm: of the options of level `k` whose codes lie in `A`. -/
noncomputable def wdOf (enc : Finset ℕ → ℕ) (k : ℕ) (A : Finset ℕ) : ℕ := wd k (optsIn enc k A)

/-- **The loss estimate.** `nor ≥ 2n` (as `CapP`) for the width `wT`, a loss `wT ≤ 2^e wU`
and `2 n e ≤ B` give `nor ≥ n` for `wU`. -/
theorem capP_of_loss {B wT wU e n : ℕ} (hT : CapP B wT (2 * n)) (hloss : wT ≤ 2 ^ e * wU)
    (he : 2 * n * e ≤ B) : CapP B wU n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact capP_zero B wU
  unfold CapP at hT ⊢
  have h1 : 2 ^ ((2 * n - 2) * B) * 2 ^ (2 * n * e) ≤ 2 ^ (2 * n * e) * wU ^ (2 * n) := by
    calc 2 ^ ((2 * n - 2) * B) * 2 ^ (2 * n * e) = 2 ^ ((2 * n - 2) * B + 2 * n * e) :=
          (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ ((2 * n - 1) * B) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have : (2 * n - 1) * B = (2 * n - 2) * B + B := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
      _ ≤ wT ^ (2 * n) := hT
      _ ≤ (2 ^ e * wU) ^ (2 * n) := Nat.pow_le_pow_left hloss _
      _ = 2 ^ (2 * n * e) * wU ^ (2 * n) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm e]
  have h2 : 2 ^ ((2 * n - 2) * B) ≤ wU ^ (2 * n) := by
    rw [Nat.mul_comm (2 ^ ((2 * n - 2) * B))] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h3 : (2 ^ ((n - 1) * B)) ^ 2 ≤ (wU ^ n) ^ 2 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    calc 2 ^ ((n - 1) * B * 2) = 2 ^ ((2 * n - 2) * B) := by
          congr 1; rw [show 2 * n - 2 = (n - 1) * 2 by omega]; ring
      _ ≤ wU ^ (2 * n) := h2
      _ = wU ^ (n * 2) := by rw [Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h3

section Thin

variable (enc : Finset ℕ → ℕ) (henc : Function.Injective enc)

theorem paperNorm_norAt (T : Set (List ℕ)) (s : List ℕ) :
    (paperNorm enc henc).norAt T s =
      capNor (capK s.length) (Bk s.length) (wdOf enc s.length ((paperNorm enc henc).succF T s)) :=
  rfl

/-- **Lemma `thin` at one coordinate.** A subtree of a condition with a uniform loss `o(B_k)` of
width at every node is a condition. -/
theorem thin_isCond {T U : Set (List ℕ)} (hT : (paperNorm enc henc).IsCond T)
    (hU : (paperNorm enc henc).IsTree U) (hUT : U ⊆ T) {ε : ℕ → ℕ} (hε : LittleOB ε)
    (hloss : ∀ s ∈ U, wdOf enc s.length ((paperNorm enc henc).succF T s) ≤
      2 ^ ε s.length * wdOf enc s.length ((paperNorm enc henc).succF U s)) :
    (paperNorm enc henc).IsCond U := by
  refine ⟨hU, fun n => ?_⟩
  obtain ⟨K1, hK1⟩ := hT.2 (2 * n)
  obtain ⟨K2, hK2⟩ := hε (2 * n)
  refine ⟨max K1 K2, fun s hs hl => ?_⟩
  have h1 := hK1 s (hUT hs) (le_of_max_le_left hl)
  rw [paperNorm_norAt, le_capNor_iff] at h1
  rw [paperNorm_norAt, le_capNor_iff]
  exact ⟨by omega, capP_of_loss h1.2 (hloss s hs) (hK2 _ (le_of_max_le_right hl))⟩

end Thin

/-! ## Pruning along thinned successor families -/

section Prune

variable {Φ : CappedNorm}

/-- `T` pruned along the allowed successors `keep s` at each node `s`. -/
def prune (T : Set (List ℕ)) (keep : List ℕ → Finset ℕ) : Set (List ℕ) :=
  {s | s ∈ T ∧ ∀ i (h : i < s.length), s[i] ∈ keep (s.take i)}

theorem prune_subset (T : Set (List ℕ)) (keep : List ℕ → Finset ℕ) : prune T keep ⊆ T :=
  fun _ hs => hs.1

theorem snoc_mem_prune {T : Set (List ℕ)} {keep : List ℕ → Finset ℕ} {s : List ℕ}
    (hs : s ∈ prune T keep) {o : ℕ} : s ++ [o] ∈ prune T keep ↔ s ++ [o] ∈ T ∧ o ∈ keep s := by
  constructor
  · rintro ⟨hT, hk⟩
    refine ⟨hT, ?_⟩
    have := hk s.length (by simp)
    simpa using this
  · rintro ⟨hT, ho⟩
    refine ⟨hT, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i s.length with h | h
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact hs.2 i h
    · have hi' : i = s.length := by simp at hi; omega
      subst hi'
      simpa using ho

/-- **Pruning gives a tree** inside `T` when every surviving node keeps a successor. -/
theorem prune_isTree {T : Set (List ℕ)} (hT : Φ.IsTree T) {keep : List ℕ → Finset ℕ}
    (hkeep : ∀ s ∈ prune T keep, ∃ o ∈ keep s, s ++ [o] ∈ T) : Φ.IsTree (prune T keep) where
  nil_mem := ⟨hT.nil_mem, fun i h => by simp at h⟩
  prefix_mem := by
    intro s t ht hst
    refine ⟨hT.prefix_mem ht.1 hst, fun i hi => ?_⟩
    have hle : s.length ≤ t.length := hst.length_le
    have e : s = t.take s.length := List.prefix_iff_eq_take.mp hst
    have h1 : s[i] = t[i]'(by omega) := hst.getElem hi
    have h2 : s.take i = t.take i := by
      rw [e, List.take_take, Nat.min_eq_left hi.le]
    rw [h1, h2]
    exact ht.2 i (by omega)
  full := (prune_subset T keep).trans hT.full
  succ := by
    intro s hs
    obtain ⟨o, ho, hso⟩ := hkeep s hs
    exact ⟨o, (snoc_mem_prune hs).mpr ⟨hso, ho⟩⟩

/-- The successor families of the pruned tree. -/
theorem succF_prune {T : Set (List ℕ)} {keep : List ℕ → Finset ℕ} {s : List ℕ}
    (hs : s ∈ prune T keep) : Φ.succF (prune T keep) s = (Φ.succF T s).filter (· ∈ keep s) := by
  ext o
  rw [Finset.mem_filter, CappedNorm.mem_succF, CappedNorm.mem_succF, snoc_mem_prune hs, and_assoc]

end Prune

/-- **Lemma `thin` for a pruned tree**: pruning a condition along families with a uniform loss
`o(B_k)` of width, keeping a successor at every surviving node, gives a condition. -/
theorem thin_prune (enc : Finset ℕ → ℕ) (henc : Function.Injective enc) {T : Set (List ℕ)}
    (hT : (paperNorm enc henc).IsCond T) {keep : List ℕ → Finset ℕ}
    (hkeep : ∀ s ∈ prune T keep, ∃ o ∈ keep s, s ++ [o] ∈ T) {ε : ℕ → ℕ} (hε : LittleOB ε)
    (hloss : ∀ s ∈ prune T keep, wdOf enc s.length ((paperNorm enc henc).succF T s) ≤
      2 ^ ε s.length * wdOf enc s.length (((paperNorm enc henc).succF T s).filter (· ∈ keep s))) :
    (paperNorm enc henc).IsCond (prune T keep) :=
  thin_isCond enc henc hT (prune_isTree hT.1 hkeep) (prune_subset T keep) hε fun s hs => by
    rw [succF_prune hs]
    exact hloss s hs

end E1154.CTM.Iterand
