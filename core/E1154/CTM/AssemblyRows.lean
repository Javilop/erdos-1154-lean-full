import Mathlib
import E1154.Closure

/-!
# Lemma C (finite certificates): rows instead of paths

Paper (`erdos-1154-hausdorff-dimension` v2.1, §6, Lemma C). Let `s` be a finite set of moves
and `Φ` a property of paths that depends only on the values at the moves of `s`. Then there is
a legal path with `Φ` iff there is a *row* with `Φ`, that is, an assignment that is legal at
every move of the canonical closure `cl T s`. The closure is finite, and the restrictions of
rows to it form a finite set: there are finitely many options of each level (`allOpts`).
So "every legal path fails `Φ`" is a statement about finitely many finite objects.

Instances:
* the hit test (2) of a bucket, which reads the digits below `⌈q·m⌉+3`;
* the exclusion (6) of a word at a level, which reads the digits below `N_k` and the move
  `(i₀, k)`;
* any condition read on the dependencies of one move (rate (5), loss of a thinning).

Uses in the internal-model route (see `DEFINABILITY-DESIGN.md` §4):
* the hypotheses of the frozen tail tables (rate, word exclusion) go from forced statements
  about the generic path to all legal paths, since every legal row can be forced (WP2);
* "every legal path of `T'` fails the test from bucket `m₀` on" is equivalent to an
  arithmetical statement about rows, so its forcing relation is definable.

## Search record (reuse first)

* Our core: `Arena.extend` (extension of a legal assignment on a closed set to a legal path),
  `Closure.cl`, `cl_closed`, `deps_sub_cl`, `deps_eq` are used as they are.
* Mathlib `v4.36.0` (`fc4f59e`): `Set.Finite.pi`, `Fintype.piFinset`; no statement about
  finitely determined games on well-founded move sets.
* topology-by-example `bc1c08a`: the closest pieces are `PartitionTight/Row.lean` and
  `PartitionForcing/Rows.lean` (rows of tables of a partition forcing, over their own row
  type); they are stated for their posets, not for `E1154.Tables`, and give no general
  rows/paths equivalence to import.
* GitHub code search (`"rows_iff_paths"`, `"finite certificates" lean`, `"LegalOn" lean`):
  nothing relevant.
-/

open Set Finset

namespace E1154.CTM

open Erdos1154 Erdos1154.Arena E1154

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

/-- An assignment is legal at every move of `V`. -/
def LegalOn (T : Tables I) (V : Finset (Move I)) (z : Path I) : Prop :=
  ∀ μ ∈ V, z μ ∈ T.offer μ z

/-- A property of paths read on the finite set of moves `s`. -/
def DeterminedBy (s : Finset (Move I)) (Φ : Path I → Prop) : Prop :=
  ∀ x y : Path I, (∀ μ ∈ s, x μ = y μ) → (Φ x ↔ Φ y)

theorem DeterminedBy.mono {s s' : Finset (Move I)} {Φ : Path I → Prop} (h : DeterminedBy s Φ)
    (hs : s ⊆ s') : DeterminedBy s' Φ :=
  fun x y hxy => h x y fun μ hμ => hxy μ (hs hμ)

theorem DeterminedBy.not {s : Finset (Move I)} {Φ : Path I → Prop} (h : DeterminedBy s Φ) :
    DeterminedBy s (fun x => ¬ Φ x) :=
  fun x y hxy => not_congr (h x y hxy)

theorem DeterminedBy.and {s : Finset (Move I)} {Φ Ψ : Path I → Prop} (h : DeterminedBy s Φ)
    (h' : DeterminedBy s Ψ) : DeterminedBy s (fun x => Φ x ∧ Ψ x) :=
  fun x y hxy => and_congr (h x y hxy) (h' x y hxy)

theorem DeterminedBy.or {s : Finset (Move I)} {Φ Ψ : Path I → Prop} (h : DeterminedBy s Φ)
    (h' : DeterminedBy s Ψ) : DeterminedBy s (fun x => Φ x ∨ Ψ x) :=
  fun x y hxy => or_congr (h x y hxy) (h' x y hxy)

theorem legalOn_of_legal {T : Tables I} {x : Path I} (h : T.Legal x) (V : Finset (Move I)) :
    LegalOn T V x :=
  fun μ _ => h μ

/-- Offers at moves of a closure only read the closure. -/
theorem offer_congr_cl (T : Tables I) (s : Finset (Move I)) {μ : Move I} (hμ : μ ∈ cl T s)
    {z z' : Path I} (h : ∀ ν ∈ cl T s, z ν = z' ν) : T.offer μ z = T.offer μ z' :=
  deps_eq T μ z z' fun ν hν => h ν (deps_sub_cl T s hμ hν)

/-- Legality on a closure depends only on the values on the closure. -/
theorem legalOn_congr (T : Tables I) (s : Finset (Move I)) {z z' : Path I}
    (h : ∀ μ ∈ cl T s, z μ = z' μ) : LegalOn T (cl T s) z ↔ LegalOn T (cl T s) z' := by
  constructor
  · intro hz μ hμ
    rw [← h μ hμ, ← offer_congr_cl T s hμ h]
    exact hz μ hμ
  · intro hz μ hμ
    rw [h μ hμ, offer_congr_cl T s hμ h]
    exact hz μ hμ

/-- Every row extends to a legal path agreeing with it on the closure
(well-ordered recursion, `Arena.extend`). -/
theorem exists_legal_extension (T : Tables I) (s : Finset (Move I)) {z : Path I}
    (hz : LegalOn T (cl T s) z) : ∃ x, T.Legal x ∧ ∀ μ ∈ cl T s, x μ = z μ := by
  obtain ⟨x, hx, hxz⟩ := Arena.extend (mlt_wf (I := I)) T.based T.nonempty
    (↑(cl T s) : Set (Move I)) z (fun μ hμ y hy => by
      rw [offer_congr_cl T s hμ (z := y) (z' := z) fun ν hν => (hy ν hν).symm]
      exact hz μ hμ)
  exact ⟨x, hx, fun μ hμ => (hxz μ hμ).symm⟩

/-- **Lemma C**, general form: legal paths with a property read on `s` correspond to rows on
the canonical closure of `s`. -/
theorem rows_iff_paths (T : Tables I) (s : Finset (Move I)) (Φ : Path I → Prop)
    (hΦ : DeterminedBy s Φ) :
    (∃ x, T.Legal x ∧ Φ x) ↔ ∃ z, LegalOn T (cl T s) z ∧ Φ z := by
  constructor
  · rintro ⟨x, hx, hΦx⟩
    exact ⟨x, legalOn_of_legal hx _, hΦx⟩
  · rintro ⟨z, hz, hΦz⟩
    obtain ⟨x, hx, hxz⟩ := exists_legal_extension T s hz
    exact ⟨x, hx, (hΦ x z fun μ hμ => hxz μ (subset_cl T s hμ)).mpr hΦz⟩

/-- **Lemma C**, universal form: every legal path fails `Φ` iff every row fails `Φ`. -/
theorem paths_iff_rows (T : Tables I) (s : Finset (Move I)) (Φ : Path I → Prop)
    (hΦ : DeterminedBy s Φ) :
    (∀ x, T.Legal x → ¬ Φ x) ↔ ∀ z, LegalOn T (cl T s) z → ¬ Φ z := by
  have h := rows_iff_paths T s Φ hΦ
  constructor
  · intro hx z hz hΦz
    obtain ⟨x, hxl, hΦx⟩ := h.mpr ⟨z, hz, hΦz⟩
    exact hx x hxl hΦx
  · intro hz x hx hΦx
    obtain ⟨z, hzl, hΦz⟩ := h.mp ⟨x, hx, hΦx⟩
    exact hz z hzl hΦz

/-! ## Finitely many rows -/

/-- Selections of level `k` are options of level `k`, members of the finite family `allOpts k`. -/
theorem mem_allOpts_of_isOpt {k : ℕ} {S : Opt} (h : IsOpt k S) : S ∈ allOpts k := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw => ?_, h.2⟩
  exact Finset.mem_range.mpr (h.1 w hw)

/-- The value of a row at a move of `V` is an option of the level of the move. -/
theorem legalOn_mem_allOpts {T : Tables I} {V : Finset (Move I)} {z : Path I}
    (hz : LegalOn T V z) {μ : Move I} (hμ : μ ∈ V) : z μ ∈ allOpts μ.2 :=
  mem_allOpts_of_isOpt (T.isOpt μ z (z μ) (hz μ hμ))

/-- The finite set of candidate rows on `V`: functions on `V` with values options of the
right level. -/
def candidates (V : Finset (Move I)) : Finset (V → Opt) :=
  Fintype.piFinset fun μ : V => allOpts μ.1.2

/-- The assignment given by a function on `V`, with the empty option outside `V`. -/
def ofRow (V : Finset (Move I)) (f : V → Opt) : Path I :=
  fun μ => if h : μ ∈ V then f ⟨μ, h⟩ else ∅

theorem ofRow_of_mem (V : Finset (Move I)) (f : V → Opt) {μ : Move I} (h : μ ∈ V) :
    ofRow V f μ = f ⟨μ, h⟩ := by
  simp [ofRow, h]

/-- The restriction of an assignment to `V`. -/
def restrict (V : Finset (Move I)) (z : Path I) : V → Opt := fun μ => z μ.1

theorem restrict_mem_candidates {T : Tables I} {V : Finset (Move I)} {z : Path I}
    (hz : LegalOn T V z) : restrict V z ∈ candidates V :=
  Fintype.mem_piFinset.mpr fun μ => legalOn_mem_allOpts hz μ.2

theorem ofRow_restrict (V : Finset (Move I)) (z : Path I) {μ : Move I} (h : μ ∈ V) :
    ofRow V (restrict V z) μ = z μ := by
  simp [ofRow, restrict, h]

/-- **Lemma C**, finite form: a legal path with a property read on `s` exists iff one of the
finitely many candidate rows on `cl T s` is legal on it and has the property. Both sides of
the equivalence after `↔` mention only the finite set `candidates (cl T s)`. -/
theorem paths_iff_candidates (T : Tables I) (s : Finset (Move I)) (Φ : Path I → Prop)
    (hΦ : DeterminedBy s Φ) :
    (∃ x, T.Legal x ∧ Φ x) ↔
      ∃ f ∈ candidates (cl T s), LegalOn T (cl T s) (ofRow (cl T s) f) ∧
        Φ (ofRow (cl T s) f) := by
  rw [rows_iff_paths T s Φ hΦ]
  constructor
  · rintro ⟨z, hz, hΦz⟩
    have hagree : ∀ μ ∈ cl T s, ofRow (cl T s) (restrict (cl T s) z) μ = z μ :=
      fun μ hμ => ofRow_restrict _ z hμ
    refine ⟨restrict (cl T s) z, restrict_mem_candidates hz,
      (legalOn_congr T s hagree).mpr hz, ?_⟩
    exact (hΦ _ z fun μ hμ => hagree μ (subset_cl T s hμ)).mpr hΦz
  · rintro ⟨f, -, hf, hΦf⟩
    exact ⟨_, hf, hΦf⟩

/-- Universal finite form. -/
theorem paths_iff_candidates' (T : Tables I) (s : Finset (Move I)) (Φ : Path I → Prop)
    (hΦ : DeterminedBy s Φ) :
    (∀ x, T.Legal x → ¬ Φ x) ↔
      ∀ f ∈ candidates (cl T s), LegalOn T (cl T s) (ofRow (cl T s) f) →
        ¬ Φ (ofRow (cl T s) f) := by
  have h := paths_iff_candidates T s Φ hΦ
  constructor
  · intro hx f hf hl hΦf
    obtain ⟨x, hxl, hΦx⟩ := h.mpr ⟨f, hf, hl, hΦf⟩
    exact hx x hxl hΦx
  · intro hf x hx hΦx
    obtain ⟨f, hfm, hl, hΦf⟩ := h.mp ⟨x, hx, hΦx⟩
    exact hf f hfm hl hΦf

/-! ## The instances of the paper -/

/-- Finitely many digits of a reading are read on a finite set of moves. -/
theorem exists_digit_set (R : Reading I) (p : ℕ) :
    ∃ s : Finset (Move I), ∀ i < p, ∀ x y : Path I, (∀ μ ∈ s, x μ = y μ) →
      R.digit i x = R.digit i y := by
  induction p with
  | zero => exact ⟨∅, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ p ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := R.finite p
    refine ⟨s ∪ t, fun i hi x y hxy => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hs i hi x y fun μ hμ => hxy μ (Finset.mem_union_left _ hμ)
    · exact ht x y fun μ hμ => hxy μ (Finset.mem_union_right _ hμ)

/-- Truncations read only the digits below the precision. -/
theorem trunc_congr_of (R : Reading I) (p : ℕ) {x y : Path I}
    (h : ∀ i < p, R.digit i x = R.digit i y) : R.trunc p x = R.trunc p y := by
  unfold Reading.trunc
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- Prefix words read only the digits below their length. -/
theorem word_congr_of (R : Reading I) (n : ℕ) {x y : Path I}
    (h : ∀ i < n, R.digit i x = R.digit i y) : R.word n x = R.word n y := by
  unfold Reading.word
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- The hit test (2) of bucket `j` is read on any set of moves reading the digits below the
precision `⌈q·m⌉+3`. -/
theorem hitTest_determined (R : Reading I) (q C : ℝ) (c : LineCode) (y : ℝ × ℝ) (j : ℕ)
    (s : Finset (Move I))
    (hs : ∀ i < ⌈q * bucketStart q j⌉₊ + 3, ∀ x x' : Path I, (∀ μ ∈ s, x μ = x' μ) →
      R.digit i x = R.digit i x') :
    DeterminedBy s (fun x => HitTest R q C c y x j) := by
  intro x x' hxx'
  have ht := trunc_congr_of R (⌈q * bucketStart q j⌉₊ + 3) fun i hi => hs i hi x x' hxx'
  dsimp only
  unfold HitTest
  rw [ht]

/-- The exclusion (6) at level `k` is read on any set of moves containing `(i₀, k)` and reading
the digits below `N_k`. -/
theorem avoidWord_determined (R : Reading I) (i₀ : I) (k : ℕ) (s : Finset (Move I))
    (hk : (i₀, k) ∈ s)
    (hs : ∀ i < Nk k, ∀ x x' : Path I, (∀ μ ∈ s, x μ = x' μ) → R.digit i x = R.digit i x') :
    DeterminedBy s (fun x => R.word (Nk k) x ∉ x (i₀, k)) := by
  intro x x' hxx'
  dsimp only
  rw [word_congr_of R (Nk k) fun i hi => hs i hi x x' hxx', hxx' _ hk]

/-- Conditions on the offer at one move are read on its dependencies. -/
theorem offer_determined (T : Tables I) (μ : Move I) (Ψ : Finset Opt → Prop) :
    DeterminedBy (deps T μ) (fun x => Ψ (T.offer μ x)) := by
  intro x x' hxx'
  dsimp only
  rw [deps_eq T μ x x' hxx']

/-- **Lemma C** as stated in the paper: for a bucket `j` there is a finite set of moves `T_j`,
the closure of the moves reading the first `⌈q·m⌉+3` digits, such that every legal path fails
the test (2) of bucket `j` iff no row on `T_j` passes it. -/
theorem lemmaC (T : Tables I) (R : Reading I) (q C : ℝ) (c : LineCode) (y : ℝ × ℝ) (j : ℕ) :
    ∃ s : Finset (Move I),
      ((∀ x, T.Legal x → ¬ HitTest R q C c y x j) ↔
        ∀ z, LegalOn T (cl T s) z → ¬ HitTest R q C c y z j) ∧
      ((∀ x, T.Legal x → ¬ HitTest R q C c y x j) ↔
        ∀ f ∈ candidates (cl T s), LegalOn T (cl T s) (ofRow (cl T s) f) →
          ¬ HitTest R q C c y (ofRow (cl T s) f) j) := by
  obtain ⟨s, hs⟩ := exists_digit_set R (⌈q * bucketStart q j⌉₊ + 3)
  have hd := hitTest_determined R q C c y j s hs
  exact ⟨s, paths_iff_rows T s _ hd, paths_iff_candidates' T s _ hd⟩

/-- A set of moves reads the digits below `p`. -/
def ReadsDigits (R : Reading I) (p : ℕ) (s : Finset (Move I)) : Prop :=
  ∀ i < p, ∀ x y : Path I, (∀ μ ∈ s, x μ = y μ) → R.digit i x = R.digit i y

/-- The conclusion of Theorem 6 in row form: every legal path fails the test (2) from bucket
`j₁` on iff, for every bucket `j ≥ j₁` and every finite set `s` of moves reading the digits
below the precision of the bucket, no candidate row on `cl T s` is legal and passes. -/
theorem noHit_iff_rows (T : Tables I) (R : Reading I) (q C : ℝ) (c : LineCode) (y : ℝ × ℝ)
    (j₁ : ℕ) :
    (∀ x, T.Legal x → ∀ j ≥ j₁, ¬ HitTest R q C c y x j) ↔
      ∀ j ≥ j₁, ∀ s : Finset (Move I), ReadsDigits R (⌈q * bucketStart q j⌉₊ + 3) s →
        ∀ f ∈ candidates (cl T s), LegalOn T (cl T s) (ofRow (cl T s) f) →
          ¬ HitTest R q C c y (ofRow (cl T s) f) j := by
  constructor
  · intro h j hj s hs
    exact (paths_iff_candidates' T s _ (hitTest_determined R q C c y j s hs)).mp
      fun x hx => h x hx j hj
  · intro h x hx j hj
    obtain ⟨s, hs⟩ := exists_digit_set R (⌈q * bucketStart q j⌉₊ + 3)
    exact (paths_iff_candidates' T s _ (hitTest_determined R q C c y j s hs)).mpr
      (h j hj s hs) x hx

/-- Word exclusion (6) in row form: from level `k₀` on no legal path selects its own prefix
word at the first coordinate, iff for every level `k ≥ k₀` and every finite set `s` of moves
containing `(i₀, k)` and reading the digits below `N_k`, no candidate row on `cl T s` does. -/
theorem avoidWords_iff_rows (T : Tables I) (R : Reading I) (i₀ : I) (k₀ : ℕ) :
    (∀ x, T.Legal x → ∀ k ≥ k₀, R.word (Nk k) x ∉ x (i₀, k)) ↔
      ∀ k ≥ k₀, ∀ s : Finset (Move I), (i₀, k) ∈ s → ReadsDigits R (Nk k) s →
        ∀ f ∈ candidates (cl T s), LegalOn T (cl T s) (ofRow (cl T s) f) →
          ¬ ¬ R.word (Nk k) (ofRow (cl T s) f) ∉ (ofRow (cl T s) f) (i₀, k) := by
  constructor
  · intro h k hk s hks hs
    exact (paths_iff_candidates' T s _ (avoidWord_determined R i₀ k s hks hs).not).mp
      fun x hx hn => hn (h x hx k hk)
  · intro h x hx k hk
    obtain ⟨s, hs⟩ := exists_digit_set R (Nk k)
    have hs' : ReadsDigits R (Nk k) (insert (i₀, k) s) := fun i hi x x' hxx' =>
      hs i hi x x' fun μ hμ => hxx' μ (Finset.mem_insert_of_mem hμ)
    have hd := avoidWord_determined R i₀ k (insert (i₀, k) s) (Finset.mem_insert_self _ _) hs'
    by_contra hw
    exact (paths_iff_candidates' T _ _ hd.not).mpr
      (h k hk _ (Finset.mem_insert_self _ _) hs') x hx (not_not.mpr hw)


/-- Word exclusion: the form of `Tables.AvoidWords`. -/
theorem avoidWords_iff (T : Tables I) (R : Reading I) (i₀ : I) :
    AvoidWords T R i₀ ↔ ∃ k₀, ∀ x, T.Legal x → ∀ k ≥ k₀, R.word (Nk k) x ∉ x (i₀, k) :=
  Iff.rfl

/-- The rate condition (5) in row form, move by move. -/
theorem offer_iff_rows (T : Tables I) (μ : Move I) (Ψ : Finset Opt → Prop) :
    (∀ x, T.Legal x → Ψ (T.offer μ x)) ↔
      ∀ f ∈ candidates (cl T (deps T μ)), LegalOn T (cl T (deps T μ)) (ofRow _ f) →
        Ψ (T.offer μ (ofRow _ f)) := by
  have h := paths_iff_candidates' T (deps T μ) _ (offer_determined T μ Ψ).not
  simp only [not_not] at h
  exact h

end

end E1154.CTM
