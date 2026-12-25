import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tree forcing with a capped norm: conditions, Axiom A orders, fusion and fronts

This is the combinatorial half of the iterand of the paper (§5, "One tree"), at the level of
Mathlib's sets. Options are given by natural-number codes. A condition is a tree of finite
sequences of options, where the option at position `i` comes from a fixed finite set `opts i`,
and the norms of the successor families tend to infinity uniformly in the level.

The paper writes the rate condition as `liminf_k min_s log wt(Succ_T(s)) / B_k ≥ 1`. With the
capped norm `nor_k(A) = max {j ≤ √B_k : log wt(A) ≥ (1 - 1/j) B_k}` (file `IterandNorm`)
this is exactly "`nor` tends to infinity uniformly", and halving a family lowers `nor` by at
most one (`CappedNorm.split`). This is what makes Baumgartner's Axiom A available: the paper's
one-step relation `≤ₙ` is not transitive, the relation `LeN` below is.

* `U ≤ₙ T` (`LeN n U T`): `U ⊆ T`, the two trees agree up to the height `ell n T` from which
  on all norms of `T` are at least `n`, and all norms of `U` from that height on are at least `n`.
* `LeN` is reflexive, transitive (`LeN.trans`), decreasing in `n` (`LeN.mono`), and fusion
  sequences have limits (`fusion`).
* `exists_front` is the paper's Lemma `one` in the form needed for Axiom A: below a condition
  and for a dense open family `D` there is a `≤ₙ`-extension which is a finite union of members
  of `D` with incomparable stems, and every condition below it lies above one of the stems.
  `exists_finite_compat` deduces the antichain clause of Axiom A. Both are stated relative to a
  class `𝒞` of trees (in the application: the trees which are reals of a countable transitive
  model), closed under cones, finite unions and the "unmarked part" `unmarked` of a condition.
  The proof is the marking argument: a node is marked when a finite tree of nodes above it with
  norms at least `n` ends in nodes where `D` can be entered; if a node at height `ell n p` were
  not marked, the unmarked part of `p` would be a condition with no extension in `D`.

Search record (25 Dec 2026): Mathlib has no tree forcing (`gh search code` for `IsPrefix` with
`fusion` in leanprover-community/mathlib4 finds only list lemmas). topology-by-example@bc1c08a
has Sacks, Miller and Laver trees as `ZFSet`s (`Forcing/Sacks/Tree.lean`,
`Forcing/Miller/Tree.lean`, `Forcing/Proper/Laver.lean`) with their own Axiom A proofs, and
creature/finite-norm forcings (`Forcing/FiniteNorm/*`, `Forcing/CreatureQSet/*`) whose norms are
of a different kind (good families, creatures); none has a norm on tree successors, so the
combinatorics is written here. The transitive-model layer reuses topology-by-example
(`IsAxiomAIn`, `isProperIn_of_isAxiomA`, `FilterMiller.Term`, `ex_real`).
-/

open Finset

namespace E1154.CTM.Iterand

/-- A level-indexed norm on finite families of options, capped at `cap k` at level `k`. The field
`split` is the halving property: removing a part of small norm from a family of large norm lowers
the norm by at most one. -/
structure CappedNorm where
  /-- The (codes of the) options at level `k`. -/
  opts : ℕ → Finset ℕ
  /-- The norm of a family of options at level `k`. -/
  nor : ℕ → Finset ℕ → ℕ
  /-- The cap of the norm at level `k`. -/
  cap : ℕ → ℕ
  nor_le_cap : ∀ k A, nor k A ≤ cap k
  nor_mono : ∀ k {A B : Finset ℕ}, A ⊆ B → nor k A ≤ nor k B
  nor_empty : ∀ k, nor k ∅ = 0
  nor_opts : ∀ k, nor k (opts k) = cap k
  cap_unbounded : ∀ n, ∃ K, ∀ k, K ≤ k → n ≤ cap k
  split : ∀ k (A B : Finset ℕ) (n m : ℕ), n ≤ m → m + 1 ≤ nor k (A ∪ B) →
    nor k B < n → m ≤ nor k A
  nor_singleton : ∀ k o, nor k {o} ≤ 1
  opts_nonempty : ∀ k, (opts k).Nonempty

/-- Nodes: finite sequences of (codes of) options. -/
abbrev Node := List ℕ

variable (Φ : CappedNorm)

namespace CappedNorm

/-! ### Trees and norms -/

/-- Nodes whose `i`-th entry is an option of level `i`. -/
def Full : Set Node := {s | ∀ i (h : i < s.length), s[i] ∈ Φ.opts i}

/-- The successor family of a node in a tree, as a finite set. -/
noncomputable def succF (T : Set Node) (s : Node) : Finset ℕ := by
  classical exact (Φ.opts s.length).filter fun o ↦ s ++ [o] ∈ T

/-- The norm of the successor family of a node. -/
noncomputable def norAt (T : Set Node) (s : Node) : ℕ := Φ.nor s.length (Φ.succF T s)

/-- Trees without terminal nodes inside the full tree. -/
structure IsTree (T : Set Node) : Prop where
  nil_mem : [] ∈ T
  prefix_mem : ∀ {s t}, t ∈ T → s <+: t → s ∈ T
  full : T ⊆ Φ.Full
  succ : ∀ s ∈ T, ∃ o, s ++ [o] ∈ T

/-- All norms from level `K` on are at least `n`. -/
def NormGe (T : Set Node) (n K : ℕ) : Prop := ∀ s ∈ T, K ≤ s.length → n ≤ Φ.norAt T s

/-- The conditions: trees whose norms tend to infinity uniformly. -/
def IsCond (T : Set Node) : Prop := Φ.IsTree T ∧ ∀ n, ∃ K, Φ.NormGe T n K

open Classical in
/-- The height from which on all norms are at least `n` (zero if there is none). -/
noncomputable def ell (n : ℕ) (T : Set Node) : ℕ :=
  if h : ∃ K, Φ.NormGe T n K then Nat.find h else 0

/-- Two trees agree up to height `K`. -/
def Agree (U T : Set Node) (K : ℕ) : Prop := ∀ s : Node, s.length ≤ K → (s ∈ U ↔ s ∈ T)

/-- The Axiom A orders. -/
def LeN (n : ℕ) (U T : Set Node) : Prop :=
  U ⊆ T ∧ Agree U T (Φ.ell n T) ∧ Φ.NormGe U n (Φ.ell n T)

variable {Φ}

theorem mem_succF {T : Set Node} {s : Node} {o : ℕ} :
    o ∈ Φ.succF T s ↔ o ∈ Φ.opts s.length ∧ s ++ [o] ∈ T := by
  classical
  unfold succF
  simp

theorem succF_mono {U T : Set Node} (h : U ⊆ T) (s : Node) : Φ.succF U s ⊆ Φ.succF T s :=
  fun _ ho ↦ mem_succF.mpr ⟨(mem_succF.mp ho).1, h (mem_succF.mp ho).2⟩

theorem norAt_mono {U T : Set Node} (h : U ⊆ T) (s : Node) : Φ.norAt U s ≤ Φ.norAt T s :=
  Φ.nor_mono _ (succF_mono h s)

theorem succF_congr {U T : Set Node} {K : ℕ} (h : Agree U T K) {s : Node}
    (hs : s.length + 1 ≤ K) : Φ.succF U s = Φ.succF T s := by
  ext o
  simp only [mem_succF]
  exact and_congr_right fun _ ↦ h _ (by simpa using hs)

theorem norAt_congr {U T : Set Node} {K : ℕ} (h : Agree U T K) {s : Node}
    (hs : s.length + 1 ≤ K) : Φ.norAt U s = Φ.norAt T s := by
  unfold norAt
  rw [succF_congr h hs]

theorem NormGe.mono_n {T : Set Node} {n m K : ℕ} (h : Φ.NormGe T n K) (hm : m ≤ n) :
    Φ.NormGe T m K := fun s hs hk ↦ hm.trans (h s hs hk)

theorem NormGe.mono_K {T : Set Node} {n K L : ℕ} (h : Φ.NormGe T n K) (hK : K ≤ L) :
    Φ.NormGe T n L := fun s hs hk ↦ h s hs (hK.trans hk)

theorem Agree.symm {U T : Set Node} {K : ℕ} (h : Agree U T K) : Agree T U K :=
  fun s hs ↦ (h s hs).symm

theorem Agree.trans {U V T : Set Node} {K : ℕ} (h : Agree U V K) (h' : Agree V T K) :
    Agree U T K := fun s hs ↦ (h s hs).trans (h' s hs)

theorem Agree.mono {U T : Set Node} {K L : ℕ} (h : Agree U T L) (hK : K ≤ L) :
    Agree U T K := fun s hs ↦ h s (hs.trans hK)

/-! ### Trees -/

theorem IsTree.exists_extend {T : Set Node} (hT : Φ.IsTree T) {s : Node} (hs : s ∈ T) :
    ∀ d : ℕ, ∃ t ∈ T, s <+: t ∧ t.length = s.length + d := by
  intro d
  induction d with
  | zero => exact ⟨s, hs, List.prefix_refl s, rfl⟩
  | succ d ih =>
    obtain ⟨t, ht, hst, hl⟩ := ih
    obtain ⟨o, ho⟩ := hT.succ t ht
    exact ⟨t ++ [o], ho, hst.trans (List.prefix_append t [o]), by simp [hl]; omega⟩

theorem IsTree.exists_level {T : Set Node} (hT : Φ.IsTree T) (k : ℕ) :
    ∃ t ∈ T, t.length = k := by
  obtain ⟨t, ht, -, hl⟩ := hT.exists_extend hT.nil_mem k
  exact ⟨t, ht, by simpa using hl⟩

theorem IsCond.tree {T : Set Node} (hT : Φ.IsCond T) : Φ.IsTree T := hT.1

theorem normGe_ell_of {T : Set Node} {n K : ℕ} (h : Φ.NormGe T n K) :
    Φ.NormGe T n (Φ.ell n T) := by
  classical
  have h' : ∃ K, Φ.NormGe T n K := ⟨K, h⟩
  simp only [ell, h', ↓reduceDIte]
  exact Nat.find_spec h'

theorem IsCond.normGe_ell {T : Set Node} (hT : Φ.IsCond T) (n : ℕ) :
    Φ.NormGe T n (Φ.ell n T) := by
  obtain ⟨K, hK⟩ := hT.2 n
  exact normGe_ell_of hK

theorem ell_le {T : Set Node} {n K : ℕ} (h : Φ.NormGe T n K) : Φ.ell n T ≤ K := by
  classical
  have h' : ∃ K, Φ.NormGe T n K := ⟨K, h⟩
  simp only [ell, h', ↓reduceDIte]
  exact Nat.find_min' h' h

theorem IsCond.normGe_iff {T : Set Node} (hT : Φ.IsCond T) {n K : ℕ} :
    Φ.NormGe T n K ↔ Φ.ell n T ≤ K :=
  ⟨ell_le, fun h ↦ (hT.normGe_ell n).mono_K h⟩

theorem ell_mono {T : Set Node} (hT : Φ.IsCond T) {m n : ℕ} (h : m ≤ n) :
    Φ.ell m T ≤ Φ.ell n T :=
  ell_le ((hT.normGe_ell n).mono_n h)

/-- A tree with all norms from height `K` on at least `n` has `n ≤ cap K`. -/
theorem le_cap_of_normGe {T : Set Node} (hT : Φ.IsTree T) {n K : ℕ} (h : Φ.NormGe T n K) :
    n ≤ Φ.cap K := by
  obtain ⟨t, ht, hl⟩ := hT.exists_level K
  have := h t ht hl.ge
  unfold norAt at this
  rw [hl] at this
  exact this.trans (Φ.nor_le_cap _ _)

/-! ### The Axiom A orders -/

theorem LeN.subset {n : ℕ} {U T : Set Node} (h : Φ.LeN n U T) : U ⊆ T := h.1

theorem LeN.refl {T : Set Node} (hT : Φ.IsCond T) (n : ℕ) : Φ.LeN n T T :=
  ⟨subset_rfl, fun _ _ ↦ Iff.rfl, hT.normGe_ell n⟩

/-- The order `≤ₙ` keeps the height `ell n`. -/
theorem LeN.ell_eq {n : ℕ} {U T : Set Node} (hT : Φ.IsCond T) (h : Φ.LeN n U T) :
    Φ.ell n U = Φ.ell n T := by
  refine le_antisymm (ell_le h.2.2) ?_
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have hU : Φ.NormGe U n (Φ.ell n U) := normGe_ell_of h.2.2
  have hTK : Φ.NormGe T n (Φ.ell n U) := fun s hs hk ↦ by
    by_cases hks : Φ.ell n T ≤ s.length
    · exact hT.normGe_ell n s hs hks
    · replace hks := not_le.mp hks
      have hsU : s ∈ U := (h.2.1 s hks.le).mpr hs
      rw [← norAt_congr h.2.1 hks]
      exact hU s hsU hk
  exact absurd (ell_le hTK) (not_le.mpr hlt)

theorem LeN.trans {n : ℕ} {V U T : Set Node} (hT : Φ.IsCond T) (h₁ : Φ.LeN n V U)
    (h₂ : Φ.LeN n U T) : Φ.LeN n V T := by
  have he := h₂.ell_eq hT
  refine ⟨h₁.1.trans h₂.1, ?_, he ▸ h₁.2.2⟩
  exact (he ▸ h₁.2.1).trans h₂.2.1

theorem LeN.mono {n : ℕ} {U T : Set Node} (hT : Φ.IsCond T) (h : Φ.LeN (n + 1) U T) :
    Φ.LeN n U T := by
  have hle : Φ.ell n T ≤ Φ.ell (n + 1) T := ell_mono hT (Nat.le_succ n)
  refine ⟨h.1, h.2.1.mono hle, fun s hs hk ↦ ?_⟩
  by_cases hks : Φ.ell (n + 1) T ≤ s.length
  · exact (Nat.le_succ n).trans (h.2.2 s hs hks)
  · replace hks := not_le.mp hks
    rw [norAt_congr h.2.1 hks]
    exact hT.normGe_ell n s (h.1 hs) hk

theorem LeN.mono' {m n : ℕ} {U T : Set Node} (hT : Φ.IsCond T) (hmn : m ≤ n)
    (h : Φ.LeN n U T) : Φ.LeN m U T := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (h.mono hT)

/-! ### Prefixes -/

theorem prefix_snoc_getElem {s w : Node} (h : s <+: w) (hlt : s.length < w.length) :
    s ++ [w[s.length]] <+: w := by
  have h1 : s = w.take s.length := List.prefix_iff_eq_take.mp h
  have h2 : w.take (s.length + 1) = w.take s.length ++ [w[s.length]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]
    rfl
  calc s ++ [w[s.length]] = w.take (s.length + 1) := by rw [h2, ← h1]
    _ <+: w := List.take_prefix _ _

/-- Two prefixes of a node are comparable. -/
theorem prefix_comparable {r s w : Node} (hr : r <+: w) (hs : s <+: w) : r <+: s ∨ s <+: r :=
  List.prefix_or_prefix_of_prefix hr hs

/-- Of two comparable nodes, the shorter one is a prefix of the longer. -/
theorem prefix_of_comparable {s w : Node} (h : s <+: w ∨ w <+: s) (hl : w.length ≤ s.length) :
    w <+: s := by
  rcases h with h | h
  · rw [h.eq_of_length (le_antisymm h.length_le hl)]
  · exact h

theorem prefix_of_prefix_of_length {r s w : Node} (hr : r <+: w) (hs : s <+: w)
    (hl : r.length ≤ s.length) : r <+: s :=
  List.prefix_of_prefix_length_le hr hs hl

theorem eq_of_prefix_of_length {r s w : Node} (hr : r <+: w) (hs : s <+: w)
    (hl : r.length = s.length) : r = s :=
  (prefix_of_prefix_of_length hr hs hl.le).eq_of_length hl

theorem snoc_inj {s s' : Node} {o o' : ℕ} (h : s ++ [o] = s' ++ [o']) : s = s' ∧ o = o' := by
  simpa using List.append_inj' h rfl

theorem length_lt_of_prefix_ne {s w : Node} (h : s <+: w) (hne : s ≠ w) : s.length < w.length :=
  lt_of_le_of_ne h.length_le fun hl ↦ hne (h.eq_of_length hl)

/-! ### Cones -/

/-- The nodes of `T` comparable with `w`. -/
def cone (T : Set Node) (w : Node) : Set Node := {s | s ∈ T ∧ (s <+: w ∨ w <+: s)}

theorem cone_subset {T : Set Node} {w : Node} : cone T w ⊆ T := fun _ h ↦ h.1

theorem succF_cone {T : Set Node} {w s : Node} (hws : w <+: s) :
    Φ.succF (cone T w) s = Φ.succF T s := by
  ext o
  simp only [mem_succF, cone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ho, h, -⟩
    exact ⟨ho, h⟩
  · rintro ⟨ho, h⟩
    exact ⟨ho, h, Or.inr (hws.trans (List.prefix_append s [o]))⟩

theorem norAt_cone {T : Set Node} {w s : Node} (hws : w <+: s) :
    Φ.norAt (cone T w) s = Φ.norAt T s := by
  unfold norAt
  rw [succF_cone hws]

theorem IsTree.cone {T : Set Node} (hT : Φ.IsTree T) {w : Node} (hw : w ∈ T) :
    Φ.IsTree (cone T w) where
  nil_mem := ⟨hT.nil_mem, Or.inl List.nil_prefix⟩
  prefix_mem := by
    rintro s t ⟨ht, htw⟩ hst
    refine ⟨hT.prefix_mem ht hst, ?_⟩
    rcases htw with htw | hwt
    · exact Or.inl (hst.trans htw)
    · exact prefix_comparable hst hwt
  full := fun s hs ↦ hT.full hs.1
  succ := by
    rintro s ⟨hs, hsw | hws⟩
    · by_cases h : s = w
      · subst h
        obtain ⟨o, ho⟩ := hT.succ s hs
        exact ⟨o, ho, Or.inr (List.prefix_append _ _)⟩
      · have hlt := length_lt_of_prefix_ne hsw h
        exact ⟨w[s.length], hT.prefix_mem hw (prefix_snoc_getElem hsw hlt),
          Or.inl (prefix_snoc_getElem hsw hlt)⟩
    · obtain ⟨o, ho⟩ := hT.succ s hs
      exact ⟨o, ho, Or.inr (hws.trans (List.prefix_append _ _))⟩

theorem IsCond.cone {T : Set Node} (hT : Φ.IsCond T) {w : Node} (hw : w ∈ T) :
    Φ.IsCond (cone T w) := by
  refine ⟨hT.tree.cone hw, fun n ↦ ?_⟩
  obtain ⟨K, hK⟩ := hT.2 n
  refine ⟨max K w.length, fun s hs hk ↦ ?_⟩
  have hws := prefix_of_comparable hs.2 (le_of_max_le_right hk)
  rw [norAt_cone hws]
  exact hK s hs.1 (le_of_max_le_left hk)

/-! ### Levels -/

/-- All full nodes of length `k`. -/
def level (Φ : CappedNorm) : ℕ → Finset Node
  | 0 => {[]}
  | k + 1 => (level Φ k).biUnion fun s ↦ (Φ.opts k).image fun o ↦ s ++ [o]

theorem mem_level {k : ℕ} {s : Node} : s ∈ Φ.level k ↔ s ∈ Φ.Full ∧ s.length = k := by
  induction k generalizing s with
  | zero =>
    simp only [level, Finset.mem_singleton, Full, Set.mem_ofPred_eq, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · exact fun h ↦ h.2
  | succ k ih =>
    simp only [level, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, o, ho, rfl⟩
      obtain ⟨hrf, hrl⟩ := ih.mp hr
      refine ⟨fun i hi ↦ ?_, by simp [hrl]⟩
      by_cases hik : i < r.length
      · rw [List.getElem_append_left hik]
        exact hrf i hik
      · have hi' : i = r.length := by simp at hi; omega
        subst hi'
        simpa [hrl] using ho
    · rintro ⟨hf, hl⟩
      obtain ⟨r, o, rfl⟩ : ∃ r o, s = r ++ [o] := by
        refine ⟨s.dropLast, s.getLast (List.ne_nil_of_length_eq_add_one hl), ?_⟩
        exact (List.dropLast_append_getLast _).symm
      have hrl : r.length = k := by simpa using hl
      refine ⟨r, ih.mpr ⟨fun i hi ↦ ?_, hrl⟩, o, ?_, rfl⟩
      · have := hf i (by simp; omega)
        rwa [List.getElem_append_left hi] at this
      · have := hf r.length (by simp)
        simpa [hrl] using this

/-! ### The full tree, branching, stems -/

theorem full_prefix {s t : Node} (ht : t ∈ Φ.Full) (hst : s <+: t) : s ∈ Φ.Full := fun i hi ↦ by
  rw [hst.getElem hi]
  exact ht i (lt_of_lt_of_le hi hst.length_le)

theorem snoc_mem_full {s : Node} (hs : s ∈ Φ.Full) {o : ℕ} (ho : o ∈ Φ.opts s.length) :
    s ++ [o] ∈ Φ.Full := fun i hi ↦ by
  by_cases h : i < s.length
  · rw [List.getElem_append_left h]
    exact hs i h
  · have hi' : i = s.length := by simp at hi; omega
    subst hi'
    simpa using ho

theorem succF_full (s : Node) (hs : s ∈ Φ.Full) : Φ.succF Φ.Full s = Φ.opts s.length := by
  ext o
  rw [mem_succF]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, snoc_mem_full hs h⟩⟩

/-- The full tree is a condition (the weakest one). -/
theorem isCond_full : Φ.IsCond Φ.Full := by
  refine ⟨⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun ht hst ↦ full_prefix ht hst,
    subset_rfl, fun s hs ↦ ?_⟩, fun n ↦ ?_⟩
  · obtain ⟨o, ho⟩ := Φ.opts_nonempty s.length
    exact ⟨o, snoc_mem_full hs ho⟩
  · obtain ⟨K, hK⟩ := Φ.cap_unbounded n
    refine ⟨K, fun s hs hk ↦ ?_⟩
    unfold norAt
    rw [succF_full s hs, Φ.nor_opts]
    exact hK _ hk

/-- A family of norm at least two has two members. -/
theorem two_le_card {k : ℕ} {A : Finset ℕ} (h : 2 ≤ Φ.nor k A) : 1 < A.card := by
  by_contra hc
  push Not at hc
  rcases Finset.card_le_one_iff_subset_singleton.mp hc with ⟨o, ho⟩
  have := (Φ.nor_mono k ho).trans (Φ.nor_singleton k o)
  omega

/-- Every condition branches. -/
theorem IsCond.exists_branching {T : Set Node} (hT : Φ.IsCond T) :
    ∃ s ∈ T, ∃ o₁ o₂, o₁ ≠ o₂ ∧ s ++ [o₁] ∈ T ∧ s ++ [o₂] ∈ T := by
  obtain ⟨K, hK⟩ := hT.2 2
  obtain ⟨s, hs, hl⟩ := hT.tree.exists_level K
  have h2 := two_le_card (hK s hs hl.ge)
  obtain ⟨o₁, h₁, o₂, h₂, hne⟩ := Finset.one_lt_card.mp h2
  exact ⟨s, hs, o₁, o₂, hne, (mem_succF.mp h₁).2, (mem_succF.mp h₂).2⟩

/-- A tree inside the cone above `s` contains `s`. -/
theorem mem_of_subset_cone {R T : Set Node} (hR : Φ.IsTree R) {s : Node}
    (hRs : R ⊆ cone T s) : s ∈ R := by
  obtain ⟨t, ht, hl⟩ := hR.exists_level s.length
  rcases (hRs ht).2 with hts | hst
  · rwa [← hts.eq_of_length hl]
  · rwa [hst.eq_of_length hl.symm]

/-! ### Witnesses for marking -/

section Marking

variable (Φ) (p : Set Node) (n : ℕ) (Init : Node → Prop)

/-- The successors of a node inside a finite set of nodes. -/
def wsucc (W : Finset Node) (w : Node) : Finset ℕ :=
  (Φ.opts w.length).filter fun o ↦ w ++ [o] ∈ W

/-- A finite tree `W` of nodes of `p` above `u` whose nodes either satisfy `Init` and have no
successors in `W`, or have a family of successors in `W` of norm at least `n`. -/
structure IsWitness (u : Node) (W : Finset Node) : Prop where
  root : u ∈ W
  mem : ∀ w ∈ W, w ∈ p
  above : ∀ w ∈ W, u <+: w
  parent : ∀ w ∈ W, w ≠ u → w.dropLast ∈ W
  step : ∀ w ∈ W, (Init w ∧ Φ.wsucc W w = ∅) ∨
    ((Φ.wsucc W w).Nonempty ∧ n ≤ Φ.nor w.length (Φ.wsucc W w))

/-- Nodes with a witness. -/
def Marked (u : Node) : Prop := ∃ W, Φ.IsWitness p n Init u W

variable {Φ p n Init}

theorem mem_wsucc {W : Finset Node} {w : Node} {o : ℕ} :
    o ∈ Φ.wsucc W w ↔ o ∈ Φ.opts w.length ∧ w ++ [o] ∈ W := by
  unfold wsucc
  simp

/-- A witness contains the nodes between its root and its members. -/
theorem IsWitness.between {u : Node} {W : Finset Node} (hW : Φ.IsWitness p n Init u W) :
    ∀ d, ∀ w ∈ W, ∀ r, u <+: r → r <+: w → w.length = r.length + d → r ∈ W := by
  intro d
  induction d with
  | zero =>
    intro w hw r _ hrw hl
    rwa [hrw.eq_of_length (by omega)]
  | succ d ih =>
    intro w hw r hur hrw hl
    have hne : w ≠ u := by
      rintro rfl
      have := hur.length_le
      have := hrw.length_le
      omega
    have hw' := hW.parent w hw hne
    refine ih _ hw' r hur ?_ (by simp [List.length_dropLast]; omega)
    have hd : w.dropLast <+: w := List.dropLast_prefix w
    exact prefix_of_prefix_of_length hrw hd (by simp [List.length_dropLast]; omega)

theorem IsWitness.mem_of_between {u : Node} {W : Finset Node} (hW : Φ.IsWitness p n Init u W)
    {w r : Node} (hw : w ∈ W) (hur : u <+: r) (hrw : r <+: w) : r ∈ W :=
  hW.between (w.length - r.length) w hw r hur hrw (by have := hrw.length_le; omega)

/-- Every member of a witness lies below a leaf. -/
theorem IsWitness.exists_leaf {u : Node} {W : Finset Node} (_hW : Φ.IsWitness p n Init u W) :
    ∀ d, ∀ w ∈ W, (∀ v ∈ W, v.length ≤ w.length + d) →
      ∃ v ∈ W, w <+: v ∧ Φ.wsucc W v = ∅ := by
  intro d
  induction d with
  | zero =>
    intro w hw hmax
    refine ⟨w, hw, List.prefix_refl w, ?_⟩
    ext o
    simp only [mem_wsucc, Finset.notMem_empty, iff_false, not_and]
    intro _ ho
    have := hmax _ ho
    simp only [List.length_append, List.length_singleton] at this
    omega
  | succ d ih =>
    intro w hw hmax
    by_cases h : Φ.wsucc W w = ∅
    · exact ⟨w, hw, List.prefix_refl w, h⟩
    · obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have ho' := (mem_wsucc.mp ho).2
      obtain ⟨v, hv, hwv, hv0⟩ := ih _ ho' fun v hv ↦ by
        have := hmax v hv
        simp
        omega
      exact ⟨v, hv, (List.prefix_append w [o]).trans hwv, hv0⟩

theorem IsWitness.exists_leaf' {u : Node} {W : Finset Node} (hW : Φ.IsWitness p n Init u W)
    {w : Node} (hw : w ∈ W) : ∃ v ∈ W, w <+: v ∧ Φ.wsucc W v = ∅ := by
  obtain ⟨d, hd⟩ : ∃ d, ∀ v ∈ W, v.length ≤ w.length + d :=
    ⟨W.sup List.length, fun v hv ↦ (Finset.le_sup (f := List.length) hv).trans (by omega)⟩
  exact hW.exists_leaf d w hw hd

/-- Leaves of a witness satisfy `Init`. -/
theorem IsWitness.init_of_leaf {u : Node} {W : Finset Node} (hW : Φ.IsWitness p n Init u W)
    {w : Node} (hw : w ∈ W) (h0 : Φ.wsucc W w = ∅) : Init w := by
  rcases hW.step w hw with h | ⟨hne, -⟩
  · exact h.1
  · rw [h0] at hne
    exact absurd hne Finset.not_nonempty_empty

/-- A leaf of a witness has no proper extension in the witness. -/
theorem IsWitness.eq_of_leaf {u : Node} {W : Finset Node} (hW : Φ.IsWitness p n Init u W)
    (hfull : p ⊆ Φ.Full) {w v : Node} (hw : w ∈ W) (h0 : Φ.wsucc W w = ∅) (hv : v ∈ W)
    (hwv : w <+: v) : w = v := by
  by_contra hne
  have hlt := length_lt_of_prefix_ne hwv hne
  have hc := prefix_snoc_getElem hwv hlt
  have hmem := hW.mem_of_between hv ((hW.above w hw).trans (List.prefix_append _ _)) hc
  have hopt : v[w.length] ∈ Φ.opts w.length := hfull (hW.mem v hv) _ hlt
  have : v[w.length] ∈ Φ.wsucc W w := mem_wsucc.mpr ⟨hopt, hmem⟩
  rw [h0] at this
  exact Finset.notMem_empty _ this

theorem marked_of_init {u : Node} (hu : u ∈ p) (h : Init u) : Φ.Marked p n Init u := by
  classical
  refine ⟨{u}, ?_⟩
  have h0 : Φ.wsucc {u} u = ∅ := by
    ext o
    simp [mem_wsucc]
  refine ⟨Finset.mem_singleton_self u, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw hne ↦ ?_,
    fun w hw ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hw]
    exact hu
  · rw [Finset.mem_singleton.mp hw]
  · exact absurd (Finset.mem_singleton.mp hw) hne
  · rw [Finset.mem_singleton.mp hw]
    exact .inl ⟨h, h0⟩

/-- A node with a family of marked successors of norm at least `n` is marked. -/
theorem marked_of_succ {u : Node} (hu : u ∈ p) {B : Finset ℕ} (hB : B ⊆ Φ.succF p u)
    (hm : ∀ o ∈ B, Φ.Marked p n Init (u ++ [o])) (hne : B.Nonempty)
    (hn : n ≤ Φ.nor u.length B) : Φ.Marked p n Init u := by
  classical
  choose! W hW using hm
  set V : Finset Node := insert u (B.biUnion W)
  have key {o o' : ℕ} (ho : o ∈ B) (ho' : o' ∈ B) {w v : Node} (hw : w ∈ W o) (hv : v ∈ W o')
      (hwv : w <+: v) : o = o' := by
    have h1 : u ++ [o] <+: v := ((hW o ho).above w hw).trans hwv
    have h2 : u ++ [o'] <+: v := (hW o' ho').above v hv
    exact (snoc_inj (eq_of_prefix_of_length h1 h2 (by simp))).2
  have hlen {o : ℕ} (ho : o ∈ B) {w : Node} (hw : w ∈ W o) : u.length < w.length := by
    have := ((hW o ho).above w hw).length_le
    simp at this
    omega
  have hmemV {w : Node} : w ∈ V ↔ w = u ∨ ∃ o ∈ B, w ∈ W o := by
    simp [V]
  have hsuccU : Φ.wsucc V u = B := by
    ext o
    rw [mem_wsucc, hmemV]
    constructor
    · rintro ⟨-, h | ⟨o', ho', h⟩⟩
      · simp at h
      · have h1 : u ++ [o'] <+: u ++ [o] := (hW o' ho').above _ h
        have := (snoc_inj (h1.eq_of_length (by simp))).2
        exact this ▸ ho'
    · intro ho
      exact ⟨(mem_succF.mp (hB ho)).1, .inr ⟨o, ho, (hW o ho).root⟩⟩
  have hsuccW {o : ℕ} (ho : o ∈ B) {w : Node} (hw : w ∈ W o) :
      Φ.wsucc V w = Φ.wsucc (W o) w := by
    ext x
    rw [mem_wsucc, mem_wsucc, hmemV]
    refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ .inr ⟨o, ho, h⟩⟩
    rintro (h | ⟨o', ho', h⟩)
    · have := hlen ho hw
      have := congrArg List.length h
      simp at this
      omega
    · rwa [key ho ho' hw h (List.prefix_append _ _)]
  refine ⟨V, Finset.mem_insert_self u _, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw hne' ↦ ?_,
    fun w hw ↦ ?_⟩
  · rcases hmemV.mp hw with rfl | ⟨o, ho, h⟩
    · exact hu
    · exact (hW o ho).mem w h
  · rcases hmemV.mp hw with rfl | ⟨o, ho, h⟩
    · exact List.prefix_refl _
    · exact (List.prefix_append u [o]).trans ((hW o ho).above w h)
  · rcases hmemV.mp hw with rfl | ⟨o, ho, h⟩
    · exact absurd rfl hne'
    · by_cases hwo : w = u ++ [o]
      · rw [hwo, List.dropLast_concat]
        exact Finset.mem_insert_self u _
      · exact hmemV.mpr (.inr ⟨o, ho, (hW o ho).parent w h hwo⟩)
  · rcases hmemV.mp hw with rfl | ⟨o, ho, h⟩
    · rw [hsuccU]
      exact .inr ⟨hne, hn⟩
    · rw [hsuccW ho h]
      exact (hW o ho).step w h

/-! ### The unmarked part of a condition -/

variable (Φ p n Init) in
/-- The nodes of `p` below `t`, and those above `t` all of whose initial segments above `t` are
not marked. -/
def unmarked (t : Node) : Set Node :=
  {s | s ∈ p ∧ (s <+: t ∨ (t <+: s ∧ ∀ r, t <+: r → r <+: s → ¬ Φ.Marked p n Init r))}

variable (Φ p n Init) in
/-- The successors of `s` in `p` which are not marked. -/
noncomputable def freeSucc (s : Node) : Finset ℕ := by
  classical exact (Φ.succF p s).filter fun o ↦ ¬ Φ.Marked p n Init (s ++ [o])

theorem mem_freeSucc {s : Node} {o : ℕ} :
    o ∈ Φ.freeSucc p n Init s ↔ o ∈ Φ.succF p s ∧ ¬ Φ.Marked p n Init (s ++ [o]) := by
  classical
  unfold freeSucc
  simp

theorem unmarked_subset {t : Node} : Φ.unmarked p n Init t ⊆ p := fun _ h ↦ h.1

theorem mem_unmarked_above {t s : Node} (ht : ¬ Φ.Marked p n Init t) (hts : t <+: s) :
    s ∈ Φ.unmarked p n Init t ↔ s ∈ p ∧ ∀ r, t <+: r → r <+: s → ¬ Φ.Marked p n Init r := by
  constructor
  · rintro ⟨hs, hst | ⟨-, h⟩⟩
    · have hst' : s = t := hst.eq_of_length (le_antisymm hst.length_le hts.length_le)
      subst hst'
      refine ⟨hs, fun r htr hrs ↦ ?_⟩
      rwa [hrs.eq_of_length (le_antisymm hrs.length_le htr.length_le)]
    · exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, .inr ⟨hts, h⟩⟩

/-- The successors of an unmarked node split into marked and unmarked ones; the unmarked ones
keep most of the norm. -/
theorem unmarked_succ (hp : Φ.IsTree p) {s : Node} (hs : s ∈ p) (hsm : ¬ Φ.Marked p n Init s)
    (hn : n ≤ Φ.norAt p s) :
    (Φ.freeSucc p n Init s).Nonempty ∧
    ∀ m, n ≤ m → m + 1 ≤ Φ.norAt p s → m ≤ Φ.nor s.length (Φ.freeSucc p n Init s) := by
  classical
  set A := Φ.freeSucc p n Init s
  set B := (Φ.succF p s).filter fun o ↦ Φ.Marked p n Init (s ++ [o])
  have hAB : A ∪ B = Φ.succF p s := by
    ext o
    simp only [A, B, Finset.mem_union, Finset.mem_filter, mem_freeSucc]
    tauto
  have hB : B = ∅ ∨ Φ.nor s.length B < n := by
    by_contra h
    push Not at h
    exact hsm (marked_of_succ hs (Finset.filter_subset _ _)
      (fun o ho ↦ (Finset.mem_filter.mp ho).2) h.1 h.2)
  have hne : (Φ.succF p s).Nonempty := by
    obtain ⟨o, ho⟩ := hp.succ s hs
    exact ⟨o, mem_succF.mpr ⟨by simpa using hp.full ho s.length (by simp), ho⟩⟩
  refine ⟨?_, fun m hnm hm ↦ ?_⟩
  · by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.empty_union] at hAB
    rcases hB with hB | hB
    · rw [hB] at hAB
      rw [← hAB] at hne
      exact Finset.not_nonempty_empty hne
    · have : Φ.nor s.length B = Φ.norAt p s := by rw [hAB]; rfl
      omega
  · rcases hB with hB | hB
    · rw [hB, Finset.union_empty] at hAB
      have : Φ.nor s.length A = Φ.norAt p s := by rw [hAB]; rfl
      omega
    · refine Φ.split s.length A B n m hnm ?_ hB
      rw [hAB]
      exact hm

theorem succF_unmarked {t s : Node} (ht : ¬ Φ.Marked p n Init t) (hts : t <+: s)
    (hs : s ∈ Φ.unmarked p n Init t) :
    Φ.succF (Φ.unmarked p n Init t) s = Φ.freeSucc p n Init s := by
  have hall := ((mem_unmarked_above ht hts).mp hs).2
  ext o
  rw [mem_succF, mem_freeSucc, mem_succF,
    mem_unmarked_above ht (hts.trans (List.prefix_append s [o]))]
  constructor
  · rintro ⟨ho, hp, h⟩
    exact ⟨⟨ho, hp⟩, h _ (hts.trans (List.prefix_append s [o])) (List.prefix_refl _)⟩
  · rintro ⟨⟨ho, hp⟩, h⟩
    refine ⟨ho, hp, fun r htr hr ↦ ?_⟩
    rcases List.prefix_concat_iff.mp hr with rfl | hr
    · exact h
    · exact hall r htr hr

theorem unmarked_isTree (hp : Φ.IsTree p) {t : Node} (htp : t ∈ p)
    (ht : ¬ Φ.Marked p n Init t) (hℓ : Φ.NormGe p n t.length) :
    Φ.IsTree (Φ.unmarked p n Init t) where
  nil_mem := ⟨hp.nil_mem, .inl List.nil_prefix⟩
  prefix_mem := by
    rintro r s ⟨hs, hst | ⟨hts, hall⟩⟩ hrs
    · exact ⟨hp.prefix_mem hs hrs, .inl (hrs.trans hst)⟩
    · refine ⟨hp.prefix_mem hs hrs, ?_⟩
      rcases prefix_comparable hrs hts with hrt | htr
      · exact .inl hrt
      · exact .inr ⟨htr, fun x htx hxr ↦ hall x htx (hxr.trans hrs)⟩
  full := fun s hs ↦ hp.full hs.1
  succ := by
    intro s hs
    have hs' := hs
    obtain ⟨hsp, hst | ⟨hts, -⟩⟩ := hs
    · by_cases heq : s = t
      · subst heq
        obtain ⟨hne, -⟩ := unmarked_succ hp hsp ht (hℓ s hsp le_rfl)
        obtain ⟨o, ho⟩ := hne
        rw [← succF_unmarked ht (List.prefix_refl s) hs'] at ho
        exact ⟨o, (mem_succF.mp ho).2⟩
      · have hlt := length_lt_of_prefix_ne hst heq
        exact ⟨t[s.length], hp.prefix_mem htp (prefix_snoc_getElem hst hlt),
          .inl (prefix_snoc_getElem hst hlt)⟩
    · have hsm := ((mem_unmarked_above ht hts).mp hs').2 s hts (List.prefix_refl s)
      obtain ⟨hne, -⟩ := unmarked_succ hp hsp hsm (hℓ s hsp hts.length_le)
      obtain ⟨o, ho⟩ := hne
      rw [← succF_unmarked ht hts hs'] at ho
      exact ⟨o, (mem_succF.mp ho).2⟩

theorem unmarked_isCond (hp : Φ.IsCond p) {t : Node} (htp : t ∈ p)
    (ht : ¬ Φ.Marked p n Init t) (hℓ : Φ.NormGe p n t.length) :
    Φ.IsCond (Φ.unmarked p n Init t) := by
  refine ⟨unmarked_isTree hp.tree htp ht hℓ, fun N ↦ ?_⟩
  refine ⟨max t.length (Φ.ell (N + n + 1) p), fun s hs hk ↦ ?_⟩
  have hts : t <+: s := by
    obtain ⟨-, hst | ⟨hts, -⟩⟩ := hs
    · exact prefix_of_comparable (.inl hst) (le_of_max_le_left hk)
    · exact hts
  have hsm := ((mem_unmarked_above ht hts).mp hs).2 s hts (List.prefix_refl s)
  have hsp := hs.1
  have hN := hp.normGe_ell (N + n + 1) s hsp (le_of_max_le_right hk)
  obtain ⟨-, hm⟩ := unmarked_succ hp.tree hsp hsm (by omega)
  have := hm (N + n) (by omega) (by omega)
  unfold norAt
  rw [succF_unmarked ht hts hs]
  omega

theorem not_marked_of_mem_unmarked {t s : Node} (ht : ¬ Φ.Marked p n Init t)
    (hs : s ∈ Φ.unmarked p n Init t) (hl : t.length ≤ s.length) : ¬ Φ.Marked p n Init s := by
  have hts : t <+: s := by
    obtain ⟨-, hst | ⟨hts, -⟩⟩ := hs
    · exact prefix_of_comparable (.inl hst) hl
    · exact hts
  exact ((mem_unmarked_above ht hts).mp hs).2 s hts (List.prefix_refl s)

end Marking

/-! ### Fusion -/

section Fusion

variable {f : ℕ → Set Node}

/-- Along a fusion sequence, each condition is `≤ₙ` every earlier `n`-th one. -/
theorem fusion_le (hc : ∀ n, Φ.IsCond (f n)) (hf : ∀ n, Φ.LeN n (f (n + 1)) (f n)) {n m : ℕ}
    (h : n ≤ m) : Φ.LeN n (f m) (f n) := by
  induction m, h using Nat.le_induction with
  | base => exact LeN.refl (hc n) n
  | succ m hnm ih => exact ((hf m).mono' (hc m) hnm).trans (hc n) ih

theorem fusion_ell_eq (hc : ∀ n, Φ.IsCond (f n)) (hf : ∀ n, Φ.LeN n (f (n + 1)) (f n))
    {n m : ℕ} (h : n ≤ m) : Φ.ell n (f m) = Φ.ell n (f n) :=
  (fusion_le hc hf h).ell_eq (hc n)

/-- The heights `ell n (f n)` of a fusion sequence are unbounded. -/
theorem fusion_ell_unbounded (hc : ∀ n, Φ.IsCond (f n)) (L : ℕ) :
    ∃ n, L ≤ Φ.ell n (f n) := by
  by_contra h
  simp only [not_exists, not_le] at h
  set B := (Finset.range (L + 1)).sup Φ.cap
  have hB := h (B + 1)
  have hc' := le_cap_of_normGe (hc (B + 1)).tree ((hc (B + 1)).normGe_ell (B + 1))
  have : Φ.cap (Φ.ell (B + 1) (f (B + 1))) ≤ B :=
    Finset.le_sup (f := Φ.cap) (Finset.mem_range.mpr (by omega))
  omega

theorem fusion_ell_mono (hc : ∀ n, Φ.IsCond (f n)) (hf : ∀ n, Φ.LeN n (f (n + 1)) (f n))
    {n m : ℕ} (h : n ≤ m) : Φ.ell n (f n) ≤ Φ.ell m (f m) := by
  rw [← fusion_ell_eq hc hf h]
  exact ell_mono (hc m) h

/-- The limit of a fusion sequence agrees with its `n`-th member up to `ell n (f n)`. -/
theorem fusion_agree (hc : ∀ n, Φ.IsCond (f n)) (hf : ∀ n, Φ.LeN n (f (n + 1)) (f n)) (n : ℕ) :
    Agree (⋂ m, f m) (f n) (Φ.ell n (f n)) := by
  intro s hs
  refine ⟨fun h ↦ Set.mem_iInter.mp h n, fun h ↦ Set.mem_iInter.mpr fun m ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · exact ((fusion_le hc hf hnm).2.1 s hs).mpr h
  · exact (fusion_le hc hf hmn).1 h

theorem fusion_isTree (hc : ∀ n, Φ.IsCond (f n)) (hf : ∀ n, Φ.LeN n (f (n + 1)) (f n)) :
    Φ.IsTree (⋂ m, f m) where
  nil_mem := Set.mem_iInter.mpr fun m ↦ (hc m).tree.nil_mem
  prefix_mem ht hst := Set.mem_iInter.mpr fun m ↦
    (hc m).tree.prefix_mem (Set.mem_iInter.mp ht m) hst
  full s hs := (hc 0).tree.full (Set.mem_iInter.mp hs 0)
  succ s hs := by
    obtain ⟨n, hn⟩ := fusion_ell_unbounded hc (s.length + 1)
    obtain ⟨o, ho⟩ := (hc n).tree.succ s (Set.mem_iInter.mp hs n)
    exact ⟨o, ((fusion_agree hc hf n) _ (by simpa using hn)).mpr ho⟩

/-- **Fusion.** A fusion sequence has a limit, which is `≤ₙ` its `n`-th member for all `n`. -/
theorem fusion (hc : ∀ n, Φ.IsCond (f n)) (hf : ∀ n, Φ.LeN n (f (n + 1)) (f n)) :
    Φ.IsCond (⋂ m, f m) ∧ ∀ n, Φ.LeN n (⋂ m, f m) (f n) := by
  have hT := fusion_isTree hc hf
  have hN (n : ℕ) : Φ.NormGe (⋂ m, f m) n (Φ.ell n (f n)) := by
    intro s hs hk
    obtain ⟨m₀, hm₀⟩ := fusion_ell_unbounded hc (s.length + 1)
    set m := max n m₀
    have hm : s.length + 1 ≤ Φ.ell m (f m) :=
      hm₀.trans (fusion_ell_mono hc hf (le_max_right n m₀))
    rw [norAt_congr (fusion_agree hc hf m) hm]
    exact (fusion_le hc hf (le_max_left n m₀)).2.2 s
      (((fusion_agree hc hf m) s (by omega)).mp hs) hk
  exact ⟨⟨hT, fun n ↦ ⟨_, hN n⟩⟩, fun n ↦
    ⟨fun s hs ↦ Set.mem_iInter.mp hs n, fusion_agree hc hf n, hN n⟩⟩

end Fusion

/-! ### Fronts: the antichain clause of Axiom A -/

section Front

variable (Φ) (𝒞 : Set (Set Node)) (D : Set (Set Node)) (p : Set Node) (n : ℕ)

/-- The nodes `w` with a condition in `𝒞 ∩ D` inside `p` with stem `w` whose norms are at least
`n` from the height of `w` on. -/
def Init (w : Node) : Prop :=
  ∃ V ∈ 𝒞, V ∈ D ∧ Φ.IsCond V ∧ V ⊆ p ∧ V ⊆ cone V w ∧ w ∈ V ∧ Φ.NormGe V n w.length

/-- Compatibility of trees, witnessed in `𝒞`. -/
def Compat (U T : Set Node) : Prop := ∃ R ∈ 𝒞, Φ.IsCond R ∧ R ⊆ U ∧ R ⊆ T

variable {Φ 𝒞 D p n}

/-- The hypotheses on the class `𝒞` of trees (in the application: the trees of a countable
transitive model) and on the family `D` (dense and open in `𝒞`). -/
structure FrontHyp (Φ : CappedNorm) (𝒞 D : Set (Set Node)) (p : Set Node) (n : ℕ) : Prop where
  cone_mem : ∀ T ∈ 𝒞, ∀ w, cone T w ∈ 𝒞
  unmarked_mem : ∀ t, Φ.unmarked p n (Φ.Init 𝒞 D p n) t ∈ 𝒞
  dense : ∀ T ∈ 𝒞, Φ.IsCond T → ∃ U ∈ 𝒞, Φ.IsCond U ∧ U ⊆ T ∧ U ∈ D
  isOpen : ∀ U ∈ D, ∀ V ∈ 𝒞, Φ.IsCond V → V ⊆ U → V ∈ D

/-- Every node of `p` at the height `ell n p` is marked. -/
theorem marked_of_level (h : FrontHyp Φ 𝒞 D p n) (hp : Φ.IsCond p) {t : Node} (htp : t ∈ p)
    (htl : t.length = Φ.ell n p) : Φ.Marked p n (Φ.Init 𝒞 D p n) t := by
  by_contra ht
  have hℓ : Φ.NormGe p n t.length := htl ▸ hp.normGe_ell n
  set S := Φ.unmarked p n (Φ.Init 𝒞 D p n) t
  have hS : Φ.IsCond S := unmarked_isCond hp htp ht hℓ
  obtain ⟨U, hU𝒞, hU, hUS, hUD⟩ := h.dense S (h.unmarked_mem t) hS
  obtain ⟨w, hwU, hwl⟩ := hU.tree.exists_level (max t.length (Φ.ell n U))
  have hV := hU.cone hwU
  have hinit : Φ.Init 𝒞 D p n w := by
    refine ⟨cone U w, h.cone_mem U hU𝒞 w,
      h.isOpen U hUD _ (h.cone_mem U hU𝒞 w) hV cone_subset, hV,
      cone_subset.trans (hUS.trans unmarked_subset), fun s hs ↦ ⟨hs, hs.2⟩,
      ⟨hwU, .inl (List.prefix_refl w)⟩, fun s hs hk ↦ ?_⟩
    have hws := prefix_of_comparable hs.2 hk
    rw [norAt_cone hws]
    exact hU.normGe_ell n s hs.1 (hwl ▸ hk |>.trans' (le_max_right _ _))
  have hwS := hUS hwU
  exact not_marked_of_mem_unmarked ht hwS (hwl ▸ le_max_left _ _)
    (marked_of_init (unmarked_subset hwS) hinit)

/-- **Fronts.** Below `p` there are finitely many pairwise incomparable nodes `w` and conditions
`V w ∈ 𝒞 ∩ D` with stem `w` whose union is a condition `≤ₙ p`, and every condition below the
union contains one of the nodes `w` and lies above it inside `V w`. -/
theorem exists_front (h : FrontHyp Φ 𝒞 D p n) (hp : Φ.IsCond p) :
    ∃ (F : Finset Node) (V : Node → Set Node),
      (∀ w ∈ F, V w ∈ 𝒞 ∧ V w ∈ D ∧ Φ.IsCond (V w) ∧ V w ⊆ p) ∧
      Φ.IsCond (⋃ w ∈ F, V w) ∧ Φ.LeN n (⋃ w ∈ F, V w) p ∧
      ∀ r, Φ.IsCond r → r ⊆ ⋃ w ∈ F, V w → ∃ w ∈ F, w ∈ r ∧ cone r w ⊆ V w := by
  classical
  set ℓ := Φ.ell n p
  set L := (Φ.level ℓ).filter (· ∈ p)
  have hmemL {t : Node} : t ∈ L ↔ t ∈ p ∧ t.length = ℓ := by
    simp only [L, Finset.mem_filter, mem_level]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hp.tree.full h.1, h.2⟩, h.1⟩⟩
  have hm (t : Node) (ht : t ∈ L) : Φ.Marked p n (Φ.Init 𝒞 D p n) t :=
    marked_of_level h hp (hmemL.mp ht).1 (hmemL.mp ht).2
  choose! W hW using hm
  set F : Finset Node := L.biUnion fun t ↦ (W t).filter fun w ↦ Φ.wsucc (W t) w = ∅
  have hmemF {w : Node} : w ∈ F ↔ ∃ t ∈ L, w ∈ W t ∧ Φ.wsucc (W t) w = ∅ := by
    simp [F]
  have hinitF (w : Node) (hw : w ∈ F) : Φ.Init 𝒞 D p n w := by
    obtain ⟨t, ht, hwt, h0⟩ := hmemF.mp hw
    exact (hW t ht).init_of_leaf hwt h0
  choose! V hV𝒞 hVD hVc hVp hVcone hwV hVn using hinitF
  set q : Set Node := ⋃ w ∈ F, V w
  have hmemq {s : Node} : s ∈ q ↔ ∃ w ∈ F, s ∈ V w := by simp [q]
  have hfull : p ⊆ Φ.Full := hp.tree.full
  -- the leaves are pairwise incomparable
  have hinc {w w' : Node} (hw : w ∈ F) (hw' : w' ∈ F) (hww' : w <+: w') : w = w' := by
    obtain ⟨t, ht, hwt, h0⟩ := hmemF.mp hw
    obtain ⟨t', ht', hwt', -⟩ := hmemF.mp hw'
    have htt' : t = t' := eq_of_prefix_of_length (((hW t ht).above w hwt).trans hww')
      ((hW t' ht').above w' hwt') (by rw [(hmemL.mp ht).2, (hmemL.mp ht').2])
    subst htt'
    exact (hW t ht).eq_of_leaf hfull hwt h0 hwt' hww'
  -- two leaves comparable with a common node above both are equal
  have hcmp {w w' x : Node} (hw : w ∈ F) (hw' : w' ∈ F) (hwx : w <+: x)
      (hx : x <+: w' ∨ w' <+: x) : w = w' := by
    rcases hx with hx | hx
    · exact hinc hw hw' (hwx.trans hx)
    · rcases prefix_comparable hwx hx with h1 | h1
      · exact hinc hw hw' h1
      · exact (hinc hw' hw h1).symm
  have hVsub (w : Node) (hw : w ∈ F) : V w ⊆ cone (V w) w := hVcone w hw
  -- each member of a witness lies below a leaf, whose condition contains it
  have hbelow {t s : Node} (ht : t ∈ L) (hs : s ∈ W t) : ∃ w ∈ F, s <+: w := by
    obtain ⟨v, hv, hsv, hv0⟩ := (hW t ht).exists_leaf' hs
    exact ⟨v, hmemF.mpr ⟨t, ht, hv, hv0⟩, hsv⟩
  have hprefq {s w : Node} (hw : w ∈ F) (hsw : s <+: w) : s ∈ q :=
    hmemq.mpr ⟨w, hw, (hVc w hw).tree.prefix_mem (hwV w hw) hsw⟩
  have hLne : ∃ t, t ∈ L := by
    obtain ⟨t, ht, hl⟩ := hp.tree.exists_level ℓ
    exact ⟨t, hmemL.mpr ⟨ht, hl⟩⟩
  have hqp : q ⊆ p := fun s hs ↦ by
    obtain ⟨w, hw, hs⟩ := hmemq.mp hs
    exact hVp w hw hs
  have hqtree : Φ.IsTree q := by
    refine ⟨?_, ?_, hqp.trans hfull, ?_⟩
    · obtain ⟨t, ht⟩ := hLne
      obtain ⟨w, hw, -⟩ := hbelow ht (hW t ht).root
      exact hprefq hw List.nil_prefix
    · intro s r hr hsr
      obtain ⟨w, hw, hr⟩ := hmemq.mp hr
      exact hmemq.mpr ⟨w, hw, (hVc w hw).tree.prefix_mem hr hsr⟩
    · intro s hs
      obtain ⟨w, hw, hs⟩ := hmemq.mp hs
      obtain ⟨o, ho⟩ := (hVc w hw).tree.succ s hs
      exact ⟨o, hmemq.mpr ⟨w, hw, ho⟩⟩
  have hsuccq {w s : Node} (hw : w ∈ F) : Φ.succF (V w) s ⊆ Φ.succF q s := fun o ho ↦
    mem_succF.mpr ⟨(mem_succF.mp ho).1, hmemq.mpr ⟨w, hw, (mem_succF.mp ho).2⟩⟩
  -- norms of the union at nodes above a leaf
  have hnorq {w s : Node} (hw : w ∈ F) : Φ.norAt (V w) s ≤ Φ.norAt q s :=
    Φ.nor_mono _ (hsuccq hw)
  -- norms of the union from the height `ℓ` on
  have hqn : Φ.NormGe q n ℓ := by
    intro s hs hk
    obtain ⟨w, hw, hsV⟩ := hmemq.mp hs
    rcases (hVsub w hw hsV).2 with hsw | hws
    · by_cases hsw' : s = w
      · subst hsw'
        exact (hVn s hw s (hwV s hw) le_rfl).trans (hnorq hw)
      · obtain ⟨t, ht, hwt, h0⟩ := hmemF.mp hw
        have htw := (hW t ht).above w hwt
        have hts : t <+: s := prefix_of_prefix_of_length htw hsw
          (by rw [(hmemL.mp ht).2]; exact hk)
        have hsW := (hW t ht).mem_of_between hwt hts hsw
        rcases (hW t ht).step s hsW with ⟨-, hs0⟩ | ⟨-, hsn⟩
        · exact absurd ((hW t ht).eq_of_leaf hfull hsW hs0 hwt hsw) hsw'
        · refine hsn.trans (Φ.nor_mono _ fun o ho ↦ ?_)
          obtain ⟨hoo, hoW⟩ := mem_wsucc.mp ho
          obtain ⟨w', hw', hsw'⟩ := hbelow ht hoW
          exact mem_succF.mpr ⟨hoo, hprefq hw' hsw'⟩
    · exact (hVn w hw s hsV hws.length_le).trans (hnorq hw)
  have hqagree : Agree q p ℓ := by
    intro s hs
    refine ⟨fun h ↦ hqp h, fun h ↦ ?_⟩
    obtain ⟨t, htp, hst, htl⟩ := hp.tree.exists_extend h (ℓ - s.length)
    have ht : t ∈ L := hmemL.mpr ⟨htp, by omega⟩
    obtain ⟨w, hw, htw⟩ := hbelow ht (hW t ht).root
    exact hprefq hw (hst.trans htw)
  have hqcond : Φ.IsCond q := by
    refine ⟨hqtree, fun N ↦ ?_⟩
    have hK (w : Node) : ∃ K, w ∈ F → Φ.NormGe (V w) N K := by
      by_cases hw : w ∈ F
      · obtain ⟨K, hK⟩ := (hVc w hw).2 N
        exact ⟨K, fun _ ↦ hK⟩
      · exact ⟨0, fun h ↦ absurd h hw⟩
    choose K hK using hK
    refine ⟨F.sup fun w ↦ max w.length (K w), fun s hs hk ↦ ?_⟩
    obtain ⟨w, hw, hsV⟩ := hmemq.mp hs
    have hle : max w.length (K w) ≤ s.length :=
      (Finset.le_sup (f := fun w ↦ max w.length (K w)) hw).trans hk
    exact (hK w hw s hsV (le_of_max_le_right hle)).trans (hnorq hw)
  refine ⟨F, V, fun w hw ↦ ⟨hV𝒞 w hw, hVD w hw, hVc w hw, hVp w hw⟩, hqcond,
    ⟨hqp, hqagree, hqn⟩, fun r hr hrq ↦ ?_⟩
  obtain ⟨s, hsr, hsl⟩ := hr.tree.exists_level (F.sup List.length + 1)
  obtain ⟨w, hw, hsV⟩ := hmemq.mp (hrq hsr)
  have hwl : w.length ≤ s.length := by
    have := Finset.le_sup (f := List.length) hw
    omega
  have hws : w <+: s := prefix_of_comparable (hVsub w hw hsV).2 hwl
  refine ⟨w, hw, hr.tree.prefix_mem hsr hws, fun x ⟨hxr, hx⟩ ↦ ?_⟩
  rcases hx with hxw | hwx
  · exact (hVc w hw).tree.prefix_mem (hwV w hw) hxw
  · obtain ⟨w', hw', hxV⟩ := hmemq.mp (hrq hxr)
    rwa [hcmp hw hw' hwx (hVsub w' hw' hxV).2]

/-- **The antichain clause.** For an antichain `𝒜` of conditions (with compatibility witnessed in
`𝒞`), below every condition and for every `n` there is a condition `≤ₙ` it compatible with only
finitely many members of `𝒜`. -/
theorem exists_finite_compat {𝒜 : Set (Set Node)}
    (hanti : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, Φ.Compat 𝒞 a b → a = b)
    (h𝒞 : ∀ T ∈ 𝒞, ∀ w, cone T w ∈ 𝒞) (hunion : ∀ U ∈ 𝒞, ∀ U' ∈ 𝒞, U ∪ U' ∈ 𝒞)
    (hempty : ∅ ∈ 𝒞)
    (hS : ∀ t, Φ.unmarked p n (Φ.Init 𝒞
      {U | (∃ a ∈ 𝒜, U ⊆ a) ∨ ∀ a ∈ 𝒜, ¬ Φ.Compat 𝒞 U a} p n) t ∈ 𝒞)
    (hp : Φ.IsCond p) :
    ∃ q ∈ 𝒞, Φ.IsCond q ∧ Φ.LeN n q p ∧ {a ∈ 𝒜 | Φ.Compat 𝒞 q a}.Finite := by
  classical
  set D : Set (Set Node) := {U | (∃ a ∈ 𝒜, U ⊆ a) ∨ ∀ a ∈ 𝒜, ¬ Φ.Compat 𝒞 U a}
  have hFH : FrontHyp Φ 𝒞 D p n := by
    refine ⟨h𝒞, hS, fun T hT hTc ↦ ?_, fun U hU V hV hVc hVU ↦ ?_⟩
    · by_cases hc : ∃ a ∈ 𝒜, Φ.Compat 𝒞 T a
      · obtain ⟨a, ha, R, hR, hRc, hRT, hRa⟩ := hc
        exact ⟨R, hR, hRc, hRT, .inl ⟨a, ha, hRa⟩⟩
      · push Not at hc
        exact ⟨T, hT, hTc, subset_rfl, .inr hc⟩
    · rcases hU with ⟨a, ha, hUa⟩ | hU
      · exact .inl ⟨a, ha, hVU.trans hUa⟩
      · refine .inr fun a ha ⟨R, hR, hRc, hRV, hRa⟩ ↦ hU a ha ⟨R, hR, hRc, hRV.trans hVU, hRa⟩
  obtain ⟨F, V, hV, hqc, hqle, hfront⟩ := exists_front hFH hp
  have hq𝒞 : (⋃ w ∈ F, V w) ∈ 𝒞 := by
    have key : ∀ G : Finset Node, G ⊆ F → (⋃ w ∈ G, V w) ∈ 𝒞 := by
      intro G
      induction G using Finset.induction_on with
      | empty => simpa using hempty
      | insert x G hx ih =>
        intro hG
        rw [Finset.set_biUnion_insert]
        exact hunion _ (hV x (hG (Finset.mem_insert_self x G))).1 _
          (ih ((Finset.subset_insert x G).trans hG))
    exact key F subset_rfl
  refine ⟨_, hq𝒞, hqc, hqle, ?_⟩
  refine Set.Finite.subset (s := ⋃ w ∈ F, {a ∈ 𝒜 | V w ⊆ a})
    (Set.Finite.biUnion F.finite_toSet fun w hw ↦ Set.Subsingleton.finite ?_) ?_
  · rintro a ⟨ha, hwa⟩ b ⟨hb, hwb⟩
    exact hanti a ha b hb ⟨V w, (hV w hw).1, (hV w hw).2.2.1, hwa, hwb⟩
  · rintro a ⟨ha, R, hR, hRc, hRq, hRa⟩
    obtain ⟨w, hw, hwR, hRw⟩ := hfront R hRc hRq
    have hR' := hRc.cone hwR
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨w, hw, ?_⟩
    rcases (hV w hw).2.1 with ⟨b, hb, hVb⟩ | hVA
    · have hab : a = b := hanti a ha b hb
        ⟨cone R w, h𝒞 R hR w, hR', cone_subset.trans hRa, hRw.trans hVb⟩
      exact ⟨ha, hab ▸ hVb⟩
    · exact absurd ⟨cone R w, h𝒞 R hR w, hR', hRw, cone_subset.trans hRa⟩ (hVA a ha)

end Front

section Arith

/-! ### Arithmetic forms

The forms of the definitions in which every quantifier ranges over nodes, numbers or finite sets.
They are the forms used to define the conditions by one bounded formula inside the models. -/

theorem prefix_iff_getD {s t : Node} :
    s <+: t ↔ s.length ≤ t.length ∧ ∀ i, i < s.length → s.getD i 0 = t.getD i 0 := by
  constructor
  · intro h
    refine ⟨h.length_le, fun i hi ↦ ?_⟩
    obtain ⟨u, rfl⟩ := h
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · rintro ⟨hl, h⟩
    refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hl]) fun i h1 h2 ↦ ?_)
    have := h i h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem (h1.trans_le hl), Option.getD_some] at this
    simp [this]

theorem mem_full_iff_getD {s : Node} :
    s ∈ Φ.Full ↔ ∀ i, i < s.length → s.getD i 0 ∈ Φ.opts i := by
  refine forall_congr' fun i ↦ ⟨fun h hi ↦ ?_, fun h hi ↦ ?_⟩
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h hi
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h hi

theorem le_norAt_iff {T : Set Node} {s : Node} {n : ℕ} :
    n ≤ Φ.norAt T s ↔ ∃ F : Finset ℕ, (F ⊆ Φ.opts s.length ∧ n ≤ Φ.nor s.length F) ∧
      ∀ t, (∃ o ∈ F, t = s ++ [o]) → t ∈ T := by
  constructor
  · intro h
    refine ⟨Φ.succF T s, ⟨fun o ho ↦ (mem_succF.mp ho).1, h⟩, ?_⟩
    rintro t ⟨o, ho, rfl⟩
    exact (mem_succF.mp ho).2
  · rintro ⟨F, ⟨hF, hn⟩, hT⟩
    refine hn.trans (Φ.nor_mono _ fun o ho ↦ mem_succF.mpr ⟨hF ho, hT _ ⟨o, ho, rfl⟩⟩)

/-- The conditions in arithmetic form. -/
theorem isCond_iff_arith {T : Set Node} : Φ.IsCond T ↔
    (∀ s ∈ T, s ∈ Φ.Full) ∧ [] ∈ T ∧ (∀ t ∈ T, ∀ s : Node, s <+: t → s ∈ T) ∧
      (∀ s ∈ T, ∃ t ∈ T, ∃ o, t = s ++ [o]) ∧
      ∀ n, ∃ K, ∀ s ∈ T, K ≤ s.length → ∃ F : Finset ℕ,
        (F ⊆ Φ.opts s.length ∧ n ≤ Φ.nor s.length F) ∧ ∀ t, (∃ o ∈ F, t = s ++ [o]) → t ∈ T := by
  constructor
  · rintro ⟨hT, hn⟩
    refine ⟨fun s hs ↦ hT.full hs, hT.nil_mem, fun t ht s hst ↦ hT.prefix_mem ht hst,
      fun s hs ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨o, ho⟩ := hT.succ s hs
      exact ⟨_, ho, o, rfl⟩
    · obtain ⟨K, hK⟩ := hn n
      exact ⟨K, fun s hs hl ↦ le_norAt_iff.mp (hK s hs hl)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h2, fun ht hst ↦ h3 _ ht _ hst, fun s hs ↦ h1 s hs, fun s hs ↦ ?_⟩, fun n ↦ ?_⟩
    · obtain ⟨t, ht, o, rfl⟩ := h4 s hs
      exact ⟨o, ht⟩
    · obtain ⟨K, hK⟩ := h5 n
      exact ⟨K, fun s hs hl ↦ le_norAt_iff.mpr (hK s hs hl)⟩

/-- The height `ell` in a form without `Nat.find`. -/
theorem ell_eq_iff {n K : ℕ} {T : Set Node} : K = Φ.ell n T ↔
    ((∃ K', Φ.NormGe T n K') ∧ Φ.NormGe T n K ∧ ∀ K' < K, ¬ Φ.NormGe T n K') ∨
      ((¬ ∃ K', Φ.NormGe T n K') ∧ K = 0) := by
  classical
  unfold ell
  by_cases h : ∃ K', Φ.NormGe T n K'
  · rw [dif_pos h, eq_comm, Nat.find_eq_iff]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
  · rw [dif_neg h]
    simp only [h, false_and, not_false_eq_true, true_and, false_or]

variable (Φ) in
/-- The witnesses of `Marked` in a form in which every quantifier ranges over nodes. -/
theorem isWitness_iff {p : Set Node} {n : ℕ} {Init : Node → Prop} {u : Node}
    {W : Finset Node} : Φ.IsWitness p n Init u W ↔
      u ∈ W ∧ (∀ w, w ∈ W → w ∈ p) ∧ (∀ w, w ∈ W → u <+: w) ∧
      (∀ w, w ∈ W → w ≠ u → ∃ v, v ∈ W ∧ ∃ o : ℕ, w = v ++ [o]) ∧
      ∀ w, w ∈ W → (Init w ∧ ¬ (Φ.wsucc W w).Nonempty) ∨
        ((Φ.wsucc W w).Nonempty ∧ (Φ.wsucc W w ⊆ Φ.opts w.length ∧
          n ≤ Φ.nor w.length (Φ.wsucc W w))) := by
  have hsub (w : Node) : Φ.wsucc W w ⊆ Φ.opts w.length := fun o ho ↦ (mem_wsucc.mp ho).1
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun w hw hwu ↦ ?_, fun w hw ↦ ?_⟩
    · have hne : w ≠ [] := by
        rintro rfl
        exact hwu (List.prefix_nil.mp (h3 _ hw)).symm
      exact ⟨w.dropLast, h4 w hw hwu, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    · rcases h5 w hw with ⟨hi, he⟩ | ⟨hne, hn⟩
      · exact .inl ⟨hi, by rw [he]; exact Finset.not_nonempty_empty⟩
      · exact .inr ⟨hne, hsub w, hn⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, fun w hw hwu ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨v, hv, o, rfl⟩ := h4 w hw hwu
      rwa [List.dropLast_concat]
    · rcases h5 w hw with ⟨hi, he⟩ | ⟨hne, -, hn⟩
      · exact .inl ⟨hi, Finset.not_nonempty_iff_eq_empty.mp he⟩
      · exact .inr ⟨hne, hn⟩

end Arith

end CappedNorm

end E1154.CTM.Iterand
