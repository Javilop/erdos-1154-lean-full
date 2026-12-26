import Mathlib
import E1154.Tables
import E1154.Game

/-!
# Canonical tables from finite reading tables (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3, "Fusion and tables", step 4): after the
fusion, the tree of the iteration at a coordinate `ξ` is read, through every height, by finite
ground tables on prefixes of the branches at earlier coordinates. This file turns such reading
tables into a table system (`Tables`) of core, with an activation and the rate (5) on **all**
paths.

Data (`CanonData`): for each coordinate `ξ` and height `h` a finite list of entries; an entry
asks the branches at finitely many coordinates `η < ξ` to start with given nodes (`req`) and
then gives a list of nodes (`val`, the nodes of height `≤ h` of the tree at `ξ`); entries are
natural-number data, so that the tables are arithmetical in a real coding the entries. The activation
levels `L ξ` come with the counting condition of `Activation`.

The offer at the move `(ξ, k)` on a path `x` (`canonOffer`): let `s` be the node of the branch
of `x` at `ξ` of height `k`, and `V` the union of the values of the entries at height
`k + 1` whose requirements `x` satisfies (independent of any enumeration of the entries). The family is the set of options `S` with `s ++ [enc S] ∈ V`. Robust
defaults make the table axioms hold on every path:
* below `L ξ`: the family if it is a singleton, else `{∅}`;
* from `L ξ` on: the family if its width is at least `2^{B_k/2}`, else all options.
Along the generic histories the family is the successor family of the evaluated tree, and the
defaults are never used (`canonOffer_of_good`); this is where activation is used.

Search record (26 Dec 2026): core `Tables` (`Tables`, `Activation`, `Rate`, `IsOpt`), `Arena`
(`Based`), `Norm` (`wd`, `allOpts`, `wd_allOpts`, `nonempty_of_wdU_pos`), `Game` (`mlt`).
WP2's `TailRound` (`ReadsBy`, `TreeRead`, `Activated`) gives the set-theoretic tables that
instantiate `CanonData`. Nothing in Mathlib or topology-by-example builds finitely based tables
from readings; the construction is new.
-/

open Finset Erdos1154

namespace E1154.CTM

variable {J : Type} [LinearOrder J]

/-- A reading table entry, on natural numbers: the requirements (code of a coordinate, initial
node of its branch as a list of option codes) and the value read (a finite list of nodes). -/
abbrev TEntry := List (ℕ × List ℕ) × List (List ℕ)

/-- The data of canonical tables. -/
structure CanonData (J : Type) [LinearOrder J] where
  /-- the coordinates, coded in `ℕ` -/
  ι : J ↪ ℕ
  /-- the entries reading the tree at `ξ` through height `h` -/
  ent : J → ℕ → Set TEntry
  fin : ∀ ξ h, (ent ξ h).Finite
  /-- activation levels -/
  L : J → ℕ
  few : ∀ k, ∃ F : Finset J, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1

variable (enc : Finset ℕ → ℕ)

/-- The node of height `k` of the branch of `x` at the coordinate `ξ`. -/
def branchNode (x : Path J) (ξ : J) (k : ℕ) : List ℕ :=
  (List.range k).map fun l => enc (x (ξ, l))

omit [LinearOrder J] in
theorem length_branchNode (x : Path J) (ξ : J) (k : ℕ) : (branchNode enc x ξ k).length = k := by
  simp [branchNode]

/-- The path `x` satisfies the requirements of the entry `e` below the coordinate `ξ`. -/
def Sat (ι : J ↪ ℕ) (ξ : J) (x : Path J) (e : TEntry) : Prop :=
  ∀ r ∈ e.1, ∃ η, ι η = r.1 ∧ η < ξ ∧ ∀ l (h : l < r.2.length), enc (x (η, l)) = r.2[l]

/-- The union of the values of the entries satisfying `P`. -/
def unionVal (P : TEntry → Prop) (E : Set TEntry) : Set (List ℕ) :=
  {t | ∃ e ∈ E, P e ∧ t ∈ e.2}

theorem unionVal_congr {P Q : TEntry → Prop} {E : Set TEntry} (h : ∀ e ∈ E, (P e ↔ Q e)) :
    unionVal P E = unionVal Q E :=
  Set.ext fun t => by
    simp only [unionVal, Set.mem_setOf_eq]
    exact exists_congr fun e => and_congr_right fun he => and_congr_left fun _ => h e he

/-- If some entry is satisfied and every satisfied entry is correct on the nodes with `R`, the
union of the values is correct on them. -/
theorem mem_unionVal_iff {P : TEntry → Prop} {E : Set TEntry} {R : List ℕ → Prop}
    {V : Set (List ℕ)} (hex : ∃ e ∈ E, P e) (hall : ∀ e ∈ E, P e → ∀ t, R t → (t ∈ e.2 ↔ t ∈ V))
    {t : List ℕ} (ht : R t) : t ∈ unionVal P E ↔ t ∈ V := by
  constructor
  · rintro ⟨e, he, hP, hte⟩
    exact (hall e he hP t ht).mp hte
  · intro htV
    obtain ⟨e, he, hP⟩ := hex
    exact ⟨e, he, hP, (hall e he hP t ht).mpr htV⟩

/-- The options `S` of level `k` with `s ++ [enc S] ∈ V`. -/
noncomputable def famAt (s : List ℕ) (V : Set (List ℕ)) (k : ℕ) : Finset Opt := by
  classical exact (allOpts k).filter fun S => s ++ [enc S] ∈ V

theorem famAt_subset (s : List ℕ) (V : Set (List ℕ)) (k : ℕ) : famAt enc s V k ⊆ allOpts k := by
  classical
  unfold famAt
  convert filter_subset _ _

theorem mem_famAt {s : List ℕ} {V : Set (List ℕ)} {k : ℕ} {S : Opt} :
    S ∈ famAt enc s V k ↔ S ∈ allOpts k ∧ s ++ [enc S] ∈ V := by
  classical
  unfold famAt
  convert mem_filter

/-- The robust offer of a family at level `k`, below or from the activation level `L`. -/
noncomputable def robust (L k : ℕ) (F : Finset Opt) : Finset Opt :=
  if k < L then (if F.card = 1 then F else {∅}) else
    (if 2 ^ (Bk k / 2) ≤ wd k F then F else allOpts k)

variable (D : CanonData J)

/-- The family read at the move `(ξ, k)` on the path `x`. -/
noncomputable def readFam (ξ : J) (k : ℕ) (x : Path J) : Finset Opt :=
  famAt enc (branchNode enc x ξ k) (unionVal (Sat enc D.ι ξ x) (D.ent ξ (k + 1))) k

/-- **The canonical offer.** -/
noncomputable def canonOffer (μ : Move J) (x : Path J) : Finset Opt :=
  robust (D.L μ.1) μ.2 (readFam enc D μ.1 μ.2 x)

/-- The moves of a requirement below `ξ`. -/
noncomputable def reqMoves (ι : J ↪ ℕ) (ξ : J) (r : ℕ × List ℕ) : Finset (Move J) := by
  classical exact if h : ∃ η, ι η = r.1 ∧ η < ξ then
    (Finset.range r.2.length).image fun l => (h.choose, l) else ∅

theorem mem_reqMoves {ι : J ↪ ℕ} {ξ : J} {r : ℕ × List ℕ} {η : J} {l : ℕ} (hη : ι η = r.1)
    (hlt : η < ξ) (hl : l < r.2.length) : (η, l) ∈ reqMoves ι ξ r := by
  have h : ∃ η, ι η = r.1 ∧ η < ξ := ⟨η, hη, hlt⟩
  have he : h.choose = η := ι.injective (h.choose_spec.1.trans hη.symm)
  unfold reqMoves
  rw [dif_pos h]
  exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, by rw [he]⟩

theorem mlt_of_mem_reqMoves {ι : J ↪ ℕ} {ξ : J} {r : ℕ × List ℕ} {ν : Move J} {k : ℕ}
    (h : ν ∈ reqMoves ι ξ r) : mlt ν (ξ, k) := by
  unfold reqMoves at h
  split_ifs at h with hex
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp h
    exact Prod.Lex.left _ _ hex.choose_spec.2
  · exact absurd h (Finset.notMem_empty _)

/-- The moves the offer at `(ξ, k)` looks at: the earlier moves at `ξ`, and the moves of the
requirements (at coordinates `< ξ`) of the entries at height `k + 1`. -/
noncomputable def canonDeps (ξ : J) (k : ℕ) : Finset (Move J) :=
  (Finset.range k).image (fun l => (ξ, l)) ∪
    (D.fin ξ (k + 1)).toFinset.biUnion fun e => e.1.toFinset.biUnion (reqMoves D.ι ξ)

theorem mlt_of_mem_canonDeps {ξ : J} {k : ℕ} {ν : Move J} (h : ν ∈ canonDeps D ξ k) :
    mlt ν (ξ, k) := by
  unfold canonDeps at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
    exact Prod.Lex.right _ (Finset.mem_range.mp hl)
  · obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp he
    exact mlt_of_mem_reqMoves hr

theorem readFam_congr {ξ : J} {k : ℕ} {x y : Path J} (h : ∀ ν ∈ canonDeps D ξ k, x ν = y ν) :
    readFam enc D ξ k x = readFam enc D ξ k y := by
  unfold readFam
  have hs : branchNode enc x ξ k = branchNode enc y ξ k := by
    unfold branchNode
    refine List.map_congr_left fun l hl => ?_
    rw [h (ξ, l) (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨l, Finset.mem_range.mpr (List.mem_range.mp hl), rfl⟩))]
  have hv : unionVal (Sat enc D.ι ξ x) (D.ent ξ (k + 1)) =
      unionVal (Sat enc D.ι ξ y) (D.ent ξ (k + 1)) := by
    refine unionVal_congr fun e he => ?_
    unfold Sat
    refine forall₂_congr fun r hr => exists_congr fun η => and_congr_right fun hη =>
      and_congr_right fun hlt => forall₂_congr fun l hl => ?_
    have hmem : (η, l) ∈ canonDeps D ξ k := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, (D.fin ξ (k + 1)).mem_toFinset.mpr he,
        Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, mem_reqMoves hη hlt hl⟩⟩)
    rw [h _ hmem]
  rw [hs, hv]

theorem isOpt_of_mem_allOpts {k : ℕ} {S : Opt} (h : S ∈ allOpts k) : IsOpt k S := by
  unfold allOpts at h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  refine ⟨fun w hw => ?_, h2⟩
  have := Finset.mem_powerset.mp h1 hw
  unfold words at this
  exact Finset.mem_range.mp this

theorem emptyOpt_mem_allOpts (k : ℕ) : (∅ : Opt) ∈ allOpts k := by
  unfold allOpts
  exact Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩

theorem robust_subset {L k : ℕ} {F : Finset Opt} (hF : F ⊆ allOpts k) : robust L k F ⊆ allOpts k := by
  unfold robust
  split_ifs
  · exact hF
  · exact Finset.singleton_subset_iff.mpr (emptyOpt_mem_allOpts k)
  · exact hF
  · exact Finset.Subset.refl _

theorem pow_le_wd_allOpts (k : ℕ) : 2 ^ (Bk k / 2) ≤ wd k (allOpts k) := by
  rw [wd_allOpts]
  have : 2 ^ (Bk k / 2) ≤ 2 ^ Bk k := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
  omega

theorem robust_nonempty (L k : ℕ) (F : Finset Opt) : (robust L k F).Nonempty := by
  unfold robust
  split_ifs with h1 h2 h3
  · exact Finset.card_pos.mp (by omega)
  · exact Finset.singleton_nonempty _
  · exact nonempty_of_wdU_pos (lt_of_lt_of_le (Nat.two_pow_pos _) h3)
  · exact ⟨∅, emptyOpt_mem_allOpts k⟩

/-- **The canonical tables.** -/
noncomputable def canonTables : Tables J where
  offer := canonOffer enc D
  based μ := ⟨canonDeps D μ.1 μ.2, fun ν hν => mlt_of_mem_canonDeps D hν, fun x y hxy => by
    unfold canonOffer
    rw [readFam_congr enc D hxy]⟩
  nonempty μ x := robust_nonempty _ _ _
  isOpt μ x S hS := isOpt_of_mem_allOpts (robust_subset (famAt_subset enc _ _ _) hS)

theorem canonTables_offer (μ : Move J) (x : Path J) :
    (canonTables enc D).offer μ x = robust (D.L μ.1) μ.2 (readFam enc D μ.1 μ.2 x) := rfl

/-- **The activation of the canonical tables.** -/
noncomputable def canonActivation : Activation (canonTables enc D) where
  L := D.L
  few := D.few
  det i k hk x := by
    show (robust (D.L i) k _).card = 1
    unfold robust
    rw [if_pos hk]
    split_ifs with h
    · exact h
    · exact Finset.card_singleton _

/-- **The rate (5) on every path** of the canonical tables. -/
theorem rate_canon : Rate (canonTables enc D) (canonActivation enc D) := by
  refine ⟨0, fun k _ i hi x _ => ?_⟩
  show 2 ^ (Bk k / 2) ≤ wd k (robust (D.L i) k _)
  have hi' : D.L i ≤ k := hi
  unfold robust
  rw [if_neg (not_lt.mpr hi')]
  split_ifs with h
  · exact h
  · exact pow_le_wd_allOpts k

/-- **Exactness**: where the read family is a singleton below the activation level and has
width at least `2^{B_k/2}` from it on, the canonical offer is the read family. -/
theorem canonOffer_of_good {ξ : J} {k : ℕ} {x : Path J}
    (h1 : k < D.L ξ → (readFam enc D ξ k x).card = 1)
    (h2 : D.L ξ ≤ k → 2 ^ (Bk k / 2) ≤ wd k (readFam enc D ξ k x)) :
    (canonTables enc D).offer (ξ, k) x = readFam enc D ξ k x := by
  rw [canonTables_offer]
  unfold robust
  split_ifs with ha hb hc
  · rfl
  · exact absurd (h1 ha) hb
  · rfl
  · exact absurd (h2 (not_lt.mp ha)) hc

end E1154.CTM
