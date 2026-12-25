import Mathlib
import E1154.Tables
import E1154.CTM.AssemblyStubs

/-!
# Freezing the branches below a stage (WP1, for WP2's `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §6, proof of Proposition `tail`): "In the
extension by the resulting prefix of length `θ`, freeze the branches at coordinates less than
`θ` to their generic values. The remaining support, ordered as before, has least member `θ`.
All finite assertions required in Section 3 hold on every legal path of these tail tables."

Here, for a table system `T` on a linearly ordered index `J`, a coordinate `θ` and a path `h`
(the generic values; only its moves below `θ` matter):
* `Tail θ`: the coordinates `≥ θ`, with least element `tailBot θ`;
* `merge θ h x`: the path that follows `h` below `θ` and `x` from `θ` on;
* `freezeTables T θ h`, `freezeActivation`, `freezeReading`: the frozen tail system, whose moves
  read their dependencies below `θ` from `h`;
* if `h` is legal below `θ` (`LegalBelow`), every legal path of the frozen tables merges into a
  legal path of `T` (`legal_merge`), so the rate (5) and the exclusion (6) pass to the frozen
  system (`rate_freeze`, `avoidWords_freeze`), with the same bounds;
* conversely a legal path `g` of `T` restricts to a legal path of the frozen tables at `g`, which
  reads the same real (`legal_restrictTail`, `val_freezeReading_restrictTail`);
* `frozenSystem_freeze`: `FrozenSystem` once the coding sees the frozen index, tables and
  reading.

**Search record (25 Dec 2026).** Core `E1154.Tables` (`Tables`, `Activation`, `Reading`,
`Rate`, `AvoidWords`), `E1154.Arena` (`Based`, `Run`), `AssemblyStubs` (`FrozenSystem`).
Mathlib: `Finset.preimage`, `Finset.subtype`, `Function.Embedding.subtype`. topology-by-example
has no table systems. Nothing to reuse beyond these.
-/

open Set

namespace E1154.CTM

open Erdos1154 Erdos1154.Arena E1154

noncomputable section

variable {J : Type} [LinearOrder J]

/-- The coordinates from `θ` on. -/
abbrev Tail (θ : J) : Type := {j : J // θ ≤ j}

/-- The least coordinate of the tail. -/
def tailBot (θ : J) : Tail θ := ⟨θ, le_rfl⟩

theorem tailBot_le (θ : J) (i : Tail θ) : tailBot θ ≤ i := i.2

/-- A move of the tail as a move of `J`. -/
def liftMove (θ : J) (ν : Move (Tail θ)) : Move J := (ν.1.1, ν.2)

theorem liftMove_injective (θ : J) : Function.Injective (liftMove θ) := by
  rintro ⟨⟨i, hi⟩, k⟩ ⟨⟨i', hi'⟩, k'⟩ h
  simp only [liftMove, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem mlt_liftMove {θ : J} {ν μ : Move (Tail θ)} :
    mlt (liftMove θ ν) (liftMove θ μ) ↔ mlt ν μ := by
  unfold mlt liftMove
  simp only [Prod.lex_def, Subtype.coe_lt_coe, Subtype.ext_iff]

/-- The moves of a finite set of moves of `J` that lie in the tail. -/
def tailPart (θ : J) (S : Finset (Move J)) : Finset (Move (Tail θ)) :=
  S.preimage (liftMove θ) (liftMove_injective θ).injOn

theorem mem_tailPart {θ : J} {S : Finset (Move J)} {ν : Move (Tail θ)} :
    ν ∈ tailPart θ S ↔ liftMove θ ν ∈ S :=
  Finset.mem_preimage

/-- The path that follows `h` below `θ` and `x` from `θ` on. -/
def merge (θ : J) (h : Path J) (x : Path (Tail θ)) : Path J := fun μ =>
  if hμ : θ ≤ μ.1 then x (⟨μ.1, hμ⟩, μ.2) else h μ

theorem merge_liftMove (θ : J) (h : Path J) (x : Path (Tail θ)) (ν : Move (Tail θ)) :
    merge θ h x (liftMove θ ν) = x ν := by
  unfold merge liftMove
  rw [dif_pos ν.1.2]

theorem merge_of_lt {θ : J} (h : Path J) (x : Path (Tail θ)) {μ : Move J} (hμ : μ.1 < θ) :
    merge θ h x μ = h μ := by
  unfold merge
  rw [dif_neg (not_le.mpr hμ)]

/-- Two paths that agree on the tail moves of `S` merge into paths that agree on `S`. -/
theorem merge_eq_on {θ : J} (h : Path J) {x y : Path (Tail θ)} {S : Finset (Move J)}
    (hxy : ∀ ν ∈ tailPart θ S, x ν = y ν) : ∀ μ ∈ S, merge θ h x μ = merge θ h y μ := by
  intro μ hμ
  by_cases hθ : θ ≤ μ.1
  · have hν : liftMove θ (⟨μ.1, hθ⟩, μ.2) = μ := rfl
    rw [← hν, merge_liftMove, merge_liftMove]
    exact hxy _ (mem_tailPart.mpr (by rw [hν]; exact hμ))
  · rw [merge_of_lt h x (not_le.mp hθ), merge_of_lt h y (not_le.mp hθ)]

/-- The restriction of a path of `J` to the tail. -/
def restrictTail (θ : J) (g : Path J) : Path (Tail θ) := fun ν => g (liftMove θ ν)

theorem merge_restrictTail (θ : J) (g : Path J) : merge θ g (restrictTail θ g) = g := by
  funext μ
  unfold merge restrictTail liftMove
  split_ifs <;> rfl

/-! ## The frozen system -/

/-- The frozen tail tables: the move `(i, k)` of the tail offers what `T` offers at `(i, k)`
on the merged path. -/
def freezeTables (T : Tables J) (θ : J) (h : Path J) : Tables (Tail θ) where
  offer ν x := T.offer (liftMove θ ν) (merge θ h x)
  based ν := by
    obtain ⟨S, hS, hf⟩ := T.based (liftMove θ ν)
    refine ⟨tailPart θ S, fun μ hμ => mlt_liftMove.mp (hS _ (mem_tailPart.mp hμ)),
      fun x y hxy => hf _ _ (merge_eq_on h hxy)⟩
  nonempty ν x := T.nonempty _ _
  isOpt ν x S hS := T.isOpt _ _ S hS

/-- The activation levels of the tail coordinates. -/
def freezeActivation {T : Tables J} (A : Activation T) (θ : J) (h : Path J) :
    Activation (freezeTables T θ h) where
  L i := A.L i.1
  few k := by
    classical
    obtain ⟨F, hF, hcard⟩ := A.few k
    refine ⟨F.subtype (fun j => θ ≤ j), fun i hi => Finset.mem_subtype.mpr (hF i.1 hi), ?_⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans hcard
  det i k hk x := A.det i.1 k hk _

/-- The frozen reading: the digits of `R` on the merged path. -/
def freezeReading (R : Reading J) (θ : J) (h : Path J) : Reading (Tail θ) where
  digit j x := R.digit j (merge θ h x)
  finite j := by
    obtain ⟨S, hS⟩ := R.finite j
    exact ⟨tailPart θ S, fun x y hxy => hS _ _ (merge_eq_on h hxy)⟩

theorem val_freezeReading (R : Reading J) (θ : J) (h : Path J) (x : Path (Tail θ)) :
    (freezeReading R θ h).val x = R.val (merge θ h x) := rfl

theorem word_freezeReading (R : Reading J) (θ : J) (h : Path J) (n : ℕ) (x : Path (Tail θ)) :
    (freezeReading R θ h).word n x = R.word n (merge θ h x) := rfl

theorem val_freezeReading_restrictTail (R : Reading J) (θ : J) (g : Path J) :
    (freezeReading R θ g).val (restrictTail θ g) = R.val g := by
  rw [val_freezeReading, merge_restrictTail]

/-! ## Legality -/

/-- `h` makes permitted choices at every move below `θ`. -/
def LegalBelow (T : Tables J) (θ : J) (h : Path J) : Prop :=
  ∀ μ : Move J, μ.1 < θ → h μ ∈ T.offer μ h

theorem legalBelow_of_legal {T : Tables J} {g : Path J} (hg : T.Legal g) (θ : J) :
    LegalBelow T θ g := fun μ _ => hg μ

/-- A move below `θ` offers the same on `h` and on any merge of `h`. -/
theorem offer_merge_of_lt (T : Tables J) {θ : J} (h : Path J) (x : Path (Tail θ)) {μ : Move J}
    (hμ : μ.1 < θ) : T.offer μ (merge θ h x) = T.offer μ h := by
  refine (T.based μ).eq fun ν hν => merge_of_lt h x ?_
  rcases Prod.lex_def.mp hν with h1 | ⟨h1, -⟩
  · exact h1.trans hμ
  · exact h1 ▸ hμ

/-- **Freezing keeps legality**: a legal path of the frozen tables merges with `h` into a legal
path of `T`, if `h` is legal below `θ`. -/
theorem legal_merge {T : Tables J} {θ : J} {h : Path J} (hh : LegalBelow T θ h)
    {x : Path (Tail θ)} (hx : (freezeTables T θ h).Legal x) : T.Legal (merge θ h x) := by
  intro μ
  by_cases hθ : θ ≤ μ.1
  · have hν : liftMove θ (⟨μ.1, hθ⟩, μ.2) = μ := rfl
    have := hx (⟨μ.1, hθ⟩, μ.2)
    rw [← hν, merge_liftMove]
    exact this
  · have hlt := not_le.mp hθ
    rw [merge_of_lt h x hlt, offer_merge_of_lt T h x hlt]
    exact hh μ hlt

/-- A legal path of `T` restricts to a legal path of the tables frozen at it. -/
theorem legal_restrictTail {T : Tables J} {g : Path J} (hg : T.Legal g) (θ : J) :
    (freezeTables T θ g).Legal (restrictTail θ g) := by
  intro ν
  show restrictTail θ g ν ∈ T.offer (liftMove θ ν) (merge θ g (restrictTail θ g))
  rw [merge_restrictTail]
  exact hg _

/-- The frozen tables are legal on the restriction of a path that agrees with `h` below `θ`. -/
theorem legal_restrictTail_of_eq {T : Tables J} {θ : J} {h g : Path J} (hg : T.Legal g)
    (hhg : ∀ μ : Move J, μ.1 < θ → h μ = g μ) :
    (freezeTables T θ h).Legal (restrictTail θ g) := by
  have hm : merge θ h (restrictTail θ g) = g := by
    funext μ
    by_cases hθ : θ ≤ μ.1
    · unfold merge restrictTail liftMove
      rw [dif_pos hθ]
    · rw [merge_of_lt h _ (not_le.mp hθ)]
      exact hhg μ (not_le.mp hθ)
  intro ν
  show restrictTail θ g ν ∈ T.offer (liftMove θ ν) (merge θ h (restrictTail θ g))
  rw [hm]
  exact hg _

/-! ## The finite assertions pass to the frozen system -/

/-- **The rate (5) passes to the frozen system**, with the same threshold. -/
theorem rate_freeze {T : Tables J} {A : Activation T} {θ : J} {h : Path J} (hh : LegalBelow T θ h)
    (hr : Rate T A) : Rate (freezeTables T θ h) (freezeActivation A θ h) := by
  obtain ⟨K, hK⟩ := hr
  exact ⟨K, fun k hk i hi x hx => hK k hk i.1 hi (merge θ h x) (legal_merge hh hx)⟩

/-- **The exclusion (6) passes to the frozen system**, at the least coordinate `θ`. -/
theorem avoidWords_freeze {T : Tables J} {R : Reading J} {θ : J} {h : Path J}
    (hh : LegalBelow T θ h) (ha : AvoidWords T R θ) :
    AvoidWords (freezeTables T θ h) (freezeReading R θ h) (tailBot θ) := by
  obtain ⟨k₀, hk₀⟩ := ha
  refine ⟨k₀, fun x hx k hk => ?_⟩
  have := hk₀ (merge θ h x) (legal_merge hh hx) k hk
  rw [word_freezeReading]
  rwa [show merge θ h x (θ, k) = x (tailBot θ, k) from merge_liftMove θ h x (tailBot θ, k)] at this

/-- The frozen index, embedded in `ℕ` through `ι`. -/
def tailEmb (ι : J ↪ ℕ) (θ : J) : Tail θ ↪ ℕ := (Function.Embedding.subtype _).trans ι

/-- **The frozen tail system is a `FrozenSystem`**: least coordinate `θ`, rate and exclusion
from those of the ground system, once the coding of the stage sees the frozen index, tables and
reading. -/
theorem frozenSystem_freeze (K : Coding) {T : Tables J} {A : Activation T} {R : Reading J}
    {θ : J} {h : Path J} (ι : J ↪ ℕ) (hh : LegalBelow T θ h) (hr : Rate T A)
    (ha : AvoidWords T R θ) (hι : K.index (tailEmb ι θ))
    (hT : K.tables (tailEmb ι θ) (freezeTables T θ h))
    (hR : K.reading (tailEmb ι θ) (freezeReading R θ h)) :
    FrozenSystem K (tailEmb ι θ) (tailBot θ) (freezeTables T θ h) (freezeActivation A θ h)
      (freezeReading R θ h) :=
  ⟨tailBot_le θ, hι, hT, hR, rate_freeze hh hr, avoidWords_freeze hh ha⟩

end

end E1154.CTM
