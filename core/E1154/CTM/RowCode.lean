import E1154.CTM.FinCode
import E1154.Closure

/-!
# Row codes of tables and readings (WP5)

Through an embedding `ι : I ↪ ℕ`, a move `μ = (i, k)` is coded by `mcode ι μ = ⟪ι i, k⟫`, and a
finite piece of a path by a list of pairs (move code, option code). The **row code** of a table
system `T` is the set of natural numbers `⟪⟨m, a⟩, F⟫` such that `m` codes a move `μ` and every
path consistent with `a` has `gcode (T.offer μ x) = F`. It is canonical: no choice of
dependency sets is involved. The row code of a reading is defined in the same way, digit by
digit. These are the reals of a model `N` through which tables and readings are coded in `N`
(`Coding.tables`, `Coding.reading` of `AssemblyStubs.lean`).

`olook S k` reads the least value attached to the key `k` in a set `S` of pairs. On a row code,
at a list that covers a base of the move, it returns the code of the offered family
(`olook_rowCode`). Its graph is arithmetical in `S` (`arith_olook`).

Search record (25 Dec 2026): core `Tables`, `Reading`, `Based`, `Essential`; nothing in
Mathlib or topology-by-example codes finitely based functions of paths by their rows (TBE's
`FiniteNorm` codes finite conditions of its own forcing, not tables of this paper).
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154 Erdos1154.Arena

variable {I : Type} (ι : I ↪ ℕ)

/-- The code of a move. -/
def mcode (μ : Move I) : ℕ := Nat.pair (ι μ.1) μ.2

theorem mcode_injective : Function.Injective (mcode ι) := fun μ ν h => by
  have h' := Nat.pair_eq_pair.mp h
  exact Prod.ext (ι.injective h'.1) h'.2

theorem mcode_level (μ : Move I) : (Nat.unpair (mcode ι μ)).2 = μ.2 := by
  simp [mcode]

/-- Coded finite pieces of paths: lists of pairs (move code, option code). -/
abbrev Asg := List (ℕ × ℕ)

/-- A path is consistent with a coded piece. -/
def Cons (a : Asg) (x : Path I) : Prop := ∀ p ∈ a, ∀ μ, mcode ι μ = p.1 → fcode (x μ) = p.2

/-- The move `μ` is assigned by `a`. -/
def Assigned (a : Asg) (μ : Move I) : Prop := ∃ s, (mcode ι μ, s) ∈ a

/-- The coded piece of `x` on a list of moves. -/
def restr (x : Path I) (l : List (Move I)) : Asg := l.map fun μ => (mcode ι μ, fcode (x μ))

theorem cons_restr (x : Path I) (l : List (Move I)) : Cons ι (restr ι x l) x := by
  intro p hp μ hμ
  obtain ⟨ν, -, rfl⟩ := List.mem_map.mp hp
  rw [mcode_injective ι hμ]

theorem assigned_restr {x : Path I} {l : List (Move I)} {μ : Move I} (h : μ ∈ l) :
    Assigned ι (restr ι x l) μ :=
  ⟨_, List.mem_map.mpr ⟨μ, h, rfl⟩⟩

/-- Two paths consistent with the same piece agree on the assigned moves. -/
theorem eq_of_cons {a : Asg} {x y : Path I} (hx : Cons ι a x) (hy : Cons ι a y) {μ : Move I}
    (hμ : Assigned ι a μ) : x μ = y μ := by
  obtain ⟨s, hs⟩ := hμ
  exact fcode_injective ((hx _ hs μ rfl).trans (hy _ hs μ rfl).symm)

/-! ## Row codes -/

variable [LinearOrder I]

/-- The row code of a table system. -/
def rowCode (T : Tables I) : Set ℕ :=
  {n | ∃ μ a F, n = Nat.pair (encode (mcode ι μ, a)) F ∧
    ∀ x, Cons ι a x → gcode (T.offer μ x) = F}

/-- The row code of a reading. -/
def digitCode (R : Reading I) : Set ℕ :=
  {n | ∃ j a b, n = Nat.pair (encode (j, a)) (encode b) ∧ ∀ x, Cons ι a x → R.digit j x = b}

/-- The least value attached to a key. -/
noncomputable def olook (S : Set ℕ) (k : ℕ) : ℕ := by
  classical exact if h : ∃ F, Nat.pair k F ∈ S then Nat.find h else 0

theorem olook_eq_iff (S : Set ℕ) (k F : ℕ) : olook S k = F ↔
    (Nat.pair k F ∈ S ∧ ∀ F' < F, Nat.pair k F' ∉ S) ∨ (F = 0 ∧ ∀ F', Nat.pair k F' ∉ S) := by
  classical
  unfold olook
  split_ifs with h
  · constructor
    · rintro rfl
      exact Or.inl ⟨Nat.find_spec h, fun F' hF' => Nat.find_min h hF'⟩
    · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
      · exact le_antisymm (Nat.find_min' h h1) (not_lt.mp fun hlt => h2 _ hlt (Nat.find_spec h))
      · exact absurd (Nat.find_spec h) (h2 _)
  · push Not at h
    constructor
    · rintro rfl; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨h1, -⟩ | ⟨rfl, -⟩)
      · exact absurd h1 (h F)
      · rfl

/-- The value attached to a key with a unique value. -/
theorem olook_of_unique {S : Set ℕ} {k F : ℕ} (hF : Nat.pair k F ∈ S)
    (hu : ∀ F', Nat.pair k F' ∈ S → F' = F) : olook S k = F := by
  rw [olook_eq_iff]
  exact Or.inl ⟨hF, fun F' hlt hF' => absurd (hu F' hF') (ne_of_lt hlt)⟩

/-- The graph of `olook` is arithmetical in the oracle. -/
theorem arith_olook (i : ℕ) : ArithOn fun O (p : ℕ × ℕ) => olook (O i) p.1 = p.2 := by
  have h : ArithOn fun O (p : ℕ × ℕ) =>
      (Nat.pair p.1 p.2 ∈ O i ∧ ∀ F' < p.2, Nat.pair p.1 F' ∉ O i) ∨
        (p.2 = 0 ∧ ∀ F', Nat.pair p.1 F' ∉ O i) := by
    arith
  exact h.of_iff fun O p => (olook_eq_iff _ _ _).symm

theorem arith_olook' {α : Type*} [Primcodable α] (i : ℕ) {k F : α → ℕ} (hk : Primrec k)
    (hF : Primrec F) : ArithOn fun O a => olook (O i) (k a) = F a :=
  (arith_olook i).comp (Primrec.pair hk hF)

/-- **Lookup in a row code.** At a piece that assigns a base of the move, consistent with `x`,
the row code returns the code of the family offered at `x`. -/
theorem olook_rowCode (T : Tables I) {μ : Move I} {a : Asg} {x : Path I} (hx : Cons ι a x)
    {D : Finset (Move I)} (hD : ∀ x y : Path I, (∀ ν ∈ D, x ν = y ν) → T.offer μ x = T.offer μ y)
    (hcov : ∀ ν ∈ D, Assigned ι a ν) :
    olook (rowCode ι T) (encode (mcode ι μ, a)) = gcode (T.offer μ x) := by
  apply olook_of_unique
  · refine ⟨μ, a, _, rfl, fun x' hx' => ?_⟩
    rw [hD x' x fun ν hν => eq_of_cons ι hx' hx (hcov ν hν)]
  · rintro F' ⟨μ', a', F'', he, hF⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp he
    obtain ⟨h2, rfl⟩ := Prod.ext_iff.mp (encode_injective h1)
    obtain rfl := mcode_injective ι h2
    exact (hF x hx).symm

/-- Lookup in a row code at a piece covering the essential coordinates. -/
theorem olook_rowCode_deps [WellFoundedLT I] (T : Tables I) {μ : Move I} {a : Asg} {x : Path I} (hx : Cons ι a x)
    (hcov : ∀ ν ∈ deps T μ, Assigned ι a ν) :
    olook (rowCode ι T) (encode (mcode ι μ, a)) = gcode (T.offer μ x) :=
  olook_rowCode ι T hx (fun x y h => deps_eq T μ x y h) hcov

/-- **Lookup in the row code of a reading.** -/
theorem olook_digitCode (R : Reading I) {j : ℕ} {a : Asg} {x : Path I} (hx : Cons ι a x)
    {D : Finset (Move I)} (hD : ∀ x y : Path I, (∀ ν ∈ D, x ν = y ν) → R.digit j x = R.digit j y)
    (hcov : ∀ ν ∈ D, Assigned ι a ν) :
    olook (digitCode ι R) (encode (j, a)) = encode (R.digit j x) := by
  apply olook_of_unique
  · refine ⟨j, a, _, rfl, fun x' hx' => ?_⟩
    exact hD x' x fun ν hν => eq_of_cons ι hx' hx (hcov ν hν)
  · rintro F' ⟨j', a', b, he, hb⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (encode_injective h1)
    rw [hb x hx]

end E1154.CTM
