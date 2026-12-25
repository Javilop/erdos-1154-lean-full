module

public import E1154.Batch

/-!
# Selection by marking and the bound for one epoch

Successes are indexed by their places in the order of selection. The
sequences of parameter values need not be injective. The mesh pairs
are a finite space, with a separate space allowed in each bucket.
The hypothesis on a new selection concerns only earlier positions,
not an arbitrary permutation of the selections.
-/

@[expose] public section

namespace Erdos1154.Arena
open Finset

variable {P X : Type*} {K J H : ℕ}

noncomputable def survivors (p : Finset P) (hit : P → ℕ → Prop) (s : Finset ℕ) :
    Finset P := by
  classical
  exact p.filter fun z => ∀ j ∈ s, hit z j

theorem mem_survivors {p : Finset P} {hit : P → ℕ → Prop} {s : Finset ℕ} {a : P} :
    a ∈ survivors p hit s ↔ a ∈ p ∧ ∀ j ∈ s, hit a j := by
  classical
  exact mem_filter

/-- A new parameter was chosen outside the cells marked for every
sublist of fewer than K earlier positions. The retained fraction is at
most c/d. Empty lists of mesh pairs require no markings. -/
def Light (p : Finset P) (hit : P → ℕ → Prop) (c d K : ℕ) (S : Finset ℕ) : Prop :=
  ∀ j ∈ S, ∀ T ⊆ S, T.card < K → (∀ i ∈ T, i < j) →
    d * (survivors p hit (insert j T)).card ≤ c * (survivors p hit T).card

variable {p : Finset P} {hit : P → ℕ → Prop} {c d : ℕ} {S : Finset ℕ}

theorem Light.decay (h : Light p hit c d K S) (T : Finset ℕ) (sub : T ⊆ S)
    (ht : T.card ≤ K) :
    d ^ T.card * (survivors p hit T).card ≤ c ^ T.card * p.card := by
  induction T using Finset.induction_on_max with
  | empty =>
    have eq : survivors p hit ∅ = p := by ext; simp [mem_survivors]
    simp [eq]
  | insert j V hearlier ih =>
    have hj : j ∉ V := fun hh => lt_irrefl _ (hearlier j hh)
    have subV := Finset.Subset.trans (subset_insert j V) sub
    have he := card_insert_of_notMem hj
    have hs := h j (sub (mem_insert_self _ _)) V subV (by omega) hearlier
    have prev := ih subV (by omega)
    rw [he, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    calc
      _ ≤ d ^ V.card * (c * (survivors p hit V).card) := Nat.mul_le_mul_left _ hs
      _ = c * (d ^ V.card * (survivors p hit V).card) := by ac_rfl
      _ ≤ c * (c ^ V.card * p.card) := Nat.mul_le_mul_left _ prev
      _ = _ := by ac_rfl

theorem Light.few (h : Light p hit c d K S) (budget : c ^ K * p.card < d ^ K)
    (a : P) (ha : a ∈ p) (T : Finset ℕ) (sub : T ⊆ S)
    (all : ∀ i ∈ T, hit a i) : T.card < K := by
  by_contra! hK
  obtain ⟨V, hv, he⟩ := exists_subset_card_eq hK
  have bound := h.decay V (Finset.Subset.trans hv sub) he.le
  rw [he] at bound
  have live : a ∈ survivors p hit V :=
    mem_survivors.mpr ⟨ha, fun i hi => all i (hv hi)⟩
  have pos := card_pos.mpr (show (survivors p hit V).Nonempty from ⟨a, live⟩)
  exact (not_le.mpr budget) ((Nat.le_mul_of_pos_right _ pos).trans bound)

/-- Relate separated readings of two paths to an actual mesh pair.
The mesh spaces for individual buckets may be tagged and put into
one ambient type P. -/
theorem sparse_of_light (S : Finset ℕ) (far : X → X → Prop)
    (test : ℕ → X → Fin J → Prop)
    (pairs : Fin J → Finset P) (two : Fin J → P → ℕ → Prop)
    (c d : Fin J → ℕ)
    (marks : ∀ m, Light (pairs m) (two m) (c m) (d m) K S)
    (cost : ∀ m, c m ^ K * (pairs m).card < d m ^ K)
    (mesh : ∀ x x' m, far x x' → ∃ a ∈ pairs m, ∀ i ∈ S,
      test i x m → test i x' m → two m a i)
    (x x' : X) (m : Fin J) (hf : far x x') (Z : Finset ℕ) (sub : Z ⊆ S)
    (hh : ∀ i ∈ Z, test i x m ∧ test i x' m) :
    Z.card ≤ K - 1 := by
  obtain ⟨a, ha, hmem⟩ := mesh x x' m hf
  have bound := (marks m).few (cost m) a ha Z sub
    (fun i hi => hmem i (sub hi) (hh i hi).1 (hh i hi).2)
  omega

variable {I W : Type*} {r : I → I → Prop}

/-- Count positions in a single epoch directly from the light-mark
condition, the mesh comparison and the winning continuations.
Multiplicity is allowed. No evaluation map is assumed injective. -/
theorem marked_epoch (wf : WellFounded r) (A : Offers I (Finset W))
    (localA : ∀ i, Based r i (A i)) (ne : ∀ i x, (A i x).Nonempty)
    (low : I → Prop) (S : Finset ℕ)
    (code : (I → Finset W) → Fin H)
    (inj : ∀ x y, Run A x → Run A y → code x = code y → ∀ i, low i → x i = y i)
    (anchor : I) (high : ¬ low anchor)
    (widthA : ∀ x, 3 * J * H < width (A anchor x))
    (word : (I → Finset W) → W) (block : W → Finset W)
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
  slalom_epoch wf A localA ne low S code inj anchor high widthA word block
    size excluded policy past ok hit won
    (sparse_of_light S (fun x x' => word x' ∉ block (word x)) hit pairs two c d
      marks cost mesh)

#print axioms Light.decay
#print axioms Light.few
#print axioms sparse_of_light

#print axioms marked_epoch

end Erdos1154.Arena

