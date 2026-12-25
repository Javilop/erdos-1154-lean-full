import E1154.CTM.CodedTest
import E1154.CTM.CodedGame
import E1154.Process

/-!
# The moves of the game of a group, on codes (WP5)

The game of group `ℓ` is played on `U T ℓ = cl T (Sl ℓ)`, the closure of the test-reading
moves under the canonical dependency lists (`deps T μ`, the essential coordinates of the
table at `μ`). Here this set is described from the row codes alone:

* `ν` is essential for a function with a finite base iff two functional pieces that differ only
  at `ν` determine different values (`essC_iff`). For the row code of `T` this gives
  `ν ∈ deps T μ` (`depC_iff`), and for the digit code it gives `ν ∈ digitDeps k` (`digDepC_iff`).
* the closure is the intersection of the finite lists that contain the sources and are closed
  under the dependency relation (`leastC_iff`): no chains are needed;
* the moves are compared through the order oracle of `ι` (`mltC_iff`).

All of it is uniformly arithmetical in the oracles. So the start of the game, `AvoidStart`, is
arithmetical in the row code of the tables, the digit code, the cuts of `y`, the line graph and
the order oracle (`avoidStart_iff_coded`).

Oracles: `0` row code of the tables, `1` digit code, `2`, `3` cuts of `y`, `4` line graph,
`5` order of `I` pulled back along `ι` (`Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i'`).

Search record (25 Dec 2026): core `Closure.lean` (`Essential`, `essOf`, `deps`, `cl`,
`clIter`, `mem_cl`, `deps_sub_cl`) and `Tests.lean` (`Sl`, `digitDeps`) are used as they are.
Mathlib has `Relation.ReflTransGen` and chains, but the least-closed-list form below avoids
chains altogether. No coded closures in Mathlib or TBE.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

section Ess

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

/-- Two functional pieces that differ only at the move with code `n` give different values. -/
def EssC (S : Set ℕ) (key : Asg → ℕ) (n : ℕ) : Prop :=
  ∃ a : Asg, ∃ s s' F F' : ℕ, Functional a ∧ n ∉ a.map Prod.fst ∧
    Nat.pair (key ((n, s) :: a)) F ∈ S ∧ Nat.pair (key ((n, s') :: a)) F' ∈ S ∧ F ≠ F'

theorem functional_cons {a : Asg} {n s : ℕ} (hf : Functional a) (hn : n ∉ a.map Prod.fst) :
    Functional ((n, s) :: a) := by
  intro p hp q hq he
  rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
  · rfl
  · exact absurd (List.mem_map.mpr ⟨q, hq, he.symm⟩) hn
  · exact absurd (List.mem_map.mpr ⟨p, hp, he⟩) hn
  · exact hf p hp q hq he

theorem cons_tail {a : Asg} {p : ℕ × ℕ} {x : Path I} (h : Cons ι (p :: a) x) : Cons ι a x :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **Essential coordinates from a code set.** -/
theorem essC_iff {β : Type*} (f : Path I → β) (enc : β → ℕ) (henc : Function.Injective enc)
    (D : Finset (Move I)) (hD : ∀ x y : Path I, (∀ ν ∈ D, x ν = y ν) → f x = f y)
    (key : Asg → ℕ) (S : Set ℕ)
    (hS : ∀ a F, Nat.pair (key a) F ∈ S → ∀ x, Cons ι a x → enc (f x) = F)
    (hS' : ∀ a F, Functional a → (∀ x, Cons ι a x → enc (f x) = F) → Nat.pair (key a) F ∈ S)
    (n : ℕ) :
    EssC S key n ↔ ∃ ν, mcode ι ν = n ∧ Essential f ν := by
  classical
  constructor
  · rintro ⟨a, s, s', F, F', hf, hn, h1, h2, hne⟩
    have hf1 := functional_cons (s := s) hf hn
    set x := overlay ι (fun _ => ∅) ((n, s) :: a)
    have hx : Cons ι ((n, s) :: a) x := cons_overlay ι hf1
    have hxF := hS _ _ h1 x hx
    by_cases hν : ∃ ν, mcode ι ν = n
    · obtain ⟨ν, rfl⟩ := hν
      refine ⟨ν, rfl, x, Function.update x ν (fdec s'), fun ρ hρ => ?_, fun he => hne ?_⟩
      · rw [Function.update_of_ne hρ]
      · have hy : Cons ι ((mcode ι ν, s') :: a) (Function.update x ν (fdec s')) := by
          intro p hp μ hμ
          rcases List.mem_cons.mp hp with rfl | hp'
          · obtain rfl := mcode_injective ι hμ
            rw [Function.update_self, fcode_fdec]
          · have hμν : μ ≠ ν := by
              rintro rfl
              exact hn (List.mem_map.mpr ⟨p, hp', hμ.symm⟩)
            rw [Function.update_of_ne hμν]
            exact cons_tail ι hx p hp' μ hμ
        rw [← hxF, ← hS _ _ h2 _ hy, he]
    · have hx' : Cons ι ((n, s') :: a) x := by
        intro p hp μ hμ
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd ⟨μ, hμ⟩ hν
        · exact cons_tail ι hx p hp μ hμ
      exact absurd (hxF.symm.trans (hS _ _ h2 x hx')) hne
  · rintro ⟨ν, rfl, x, y, hxy, hne⟩
    set a := restr ι x ((D.erase ν).toList)
    have hn : mcode ι ν ∉ a.map Prod.fst := by
      intro h
      obtain ⟨p, hp, hp'⟩ := List.mem_map.mp h
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hp
      rw [mcode_injective ι hp'] at hρ
      simp at hρ
    have hassn : ∀ ρ ∈ D, ρ ≠ ν → Assigned ι a ρ := fun ρ hρ hne' =>
      assigned_restr ι (by simp [hρ, hne'])
    refine ⟨a, fcode (x ν), fcode (y ν), enc (f x), enc (f y), functional_restr ι x _, hn,
      hS' _ _ (functional_cons (functional_restr ι x _) hn) fun x' hx' => ?_,
      hS' _ _ (functional_cons (functional_restr ι x _) hn) fun x' hx' => ?_, fun he => hne (henc he)⟩
    · congr 1
      refine hD _ _ fun ρ hρ => ?_
      by_cases he : ρ = ν
      · subst he
        exact fcode_injective (hx' _ List.mem_cons_self ρ rfl)
      · exact eq_of_cons ι (cons_tail ι hx') (cons_restr ι x _) (hassn ρ hρ he)
    · congr 1
      refine hD _ _ fun ρ hρ => ?_
      by_cases he : ρ = ν
      · subst he
        exact fcode_injective (hx' _ List.mem_cons_self ρ rfl)
      · rw [eq_of_cons ι (cons_tail ι hx') (cons_restr ι x _) (hassn ρ hρ he)]
        exact hxy ρ he

theorem mem_rowCode_iff (T : Tables I) (μ : Move I) (a : Asg) (F : ℕ) :
    Nat.pair (encode (mcode ι μ, a)) F ∈ rowCode ι T ↔
      ∀ x, Cons ι a x → gcode (T.offer μ x) = F := by
  constructor
  · rintro ⟨μ', a', F', he, h⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp he
    obtain ⟨h2, rfl⟩ := Prod.ext_iff.mp (encode_injective h1)
    obtain rfl := mcode_injective ι h2
    exact h
  · intro h
    exact ⟨μ, a, F, rfl, h⟩

theorem mem_digitCode_of (R : Reading I) (k : ℕ) {a : Asg} {F : ℕ}
    (h : Nat.pair (encode (k, a)) F ∈ digitCode ι R) :
    ∀ x, Cons ι a x → encode (R.digit k x) = F := by
  obtain ⟨k', a', b, he, h⟩ := h
  obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp he
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (encode_injective h1)
  intro x hx
  rw [h x hx]

theorem mem_digitCode_of_functional (R : Reading I) (k : ℕ) {a : Asg} {F : ℕ}
    (hf : Functional a) (h : ∀ x, Cons ι a x → encode (R.digit k x) = F) :
    Nat.pair (encode (k, a)) F ∈ digitCode ι R := by
  have hx := cons_overlay ι (x₀ := fun _ => ∅) hf
  refine ⟨k, a, R.digit k (overlay ι (fun _ => ∅) a), by rw [h _ hx], fun x' hx' => ?_⟩
  exact encode_injective ((h x' hx').trans (h _ hx).symm)

/-! ## Dependencies on codes -/

/-- `n` codes a move on which the table at the move with code `m` depends (oracle `0`). -/
def depC (O : Oracle) (m n : ℕ) : Prop := EssC (O 0) (fun a => encode (m, a)) n

/-- `n` codes a move read by digit `k` (oracle `1`). -/
def digDepC (O : Oracle) (k n : ℕ) : Prop := EssC (O 1) (fun a => encode (k, a)) n

theorem depC_iff (T : Tables I) {O : Oracle} (hO : O 0 = rowCode ι T) (μ : Move I) (n : ℕ) :
    depC O (mcode ι μ) n ↔ ∃ ν, mcode ι ν = n ∧ ν ∈ deps T μ := by
  simp only [mem_deps_iff]
  unfold depC
  rw [hO]
  exact essC_iff ι (T.offer μ) gcode gcode_injective _ (Classical.choose_spec (T.based μ)).2 _ _
    (fun a F h => (mem_rowCode_iff ι T μ a F).mp h)
    (fun a F _ h => (mem_rowCode_iff ι T μ a F).mpr h) n

theorem depC_valid (T : Tables I) {O : Oracle} (hO : O 0 = rowCode ι T) {m n : ℕ}
    (h : depC O m n) : ∃ μ, mcode ι μ = m := by
  obtain ⟨a, s, -, F, -, -, -, h1, -⟩ := h
  rw [hO] at h1
  obtain ⟨μ, a', F', he, -⟩ := h1
  obtain ⟨h1, -⟩ := Nat.pair_eq_pair.mp he
  exact ⟨μ, (Prod.ext_iff.mp (encode_injective h1)).1.symm⟩

theorem depC_iff' (T : Tables I) {O : Oracle} (hO : O 0 = rowCode ι T) (m n : ℕ) :
    depC O m n ↔ ∃ μ ν, mcode ι μ = m ∧ mcode ι ν = n ∧ ν ∈ deps T μ := by
  constructor
  · intro h
    obtain ⟨μ, rfl⟩ := depC_valid ι T hO h
    obtain ⟨ν, hν, h⟩ := (depC_iff ι T hO μ n).mp h
    exact ⟨μ, ν, rfl, hν, h⟩
  · rintro ⟨μ, ν, rfl, hν, h⟩
    exact (depC_iff ι T hO μ n).mpr ⟨ν, hν, h⟩

theorem digDepC_iff (R : Reading I) {O : Oracle} (hO : O 1 = digitCode ι R) (k n : ℕ) :
    digDepC O k n ↔ ∃ ν, mcode ι ν = n ∧ Essential (R.digit k) ν := by
  unfold digDepC
  rw [hO]
  exact essC_iff ι (R.digit k) encode encode_injective _ (Classical.choose_spec (R.finite k)) _ _
    (fun a F h => mem_digitCode_of ι R k h) (fun a F hf h => mem_digitCode_of_functional ι R k hf h) n

/-! ## The order of moves on codes -/

/-- The order of moves on codes, through the order oracle `5`. -/
def mltC (O : Oracle) (m m' : ℕ) : Prop :=
  Nat.pair (Nat.unpair m).1 (Nat.unpair m').1 ∈ O 5 ∨
    ((Nat.unpair m).1 = (Nat.unpair m').1 ∧ (Nat.unpair m).2 < (Nat.unpair m').2)

theorem mltC_iff {O : Oracle} (hO : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i')
    (μ ν : Move I) : mltC O (mcode ι μ) (mcode ι ν) ↔ mlt μ ν := by
  unfold mltC mcode mlt
  simp only [Nat.unpair_pair, hO, Prod.lex_def, ι.injective.eq_iff]

/-! ## Closures as least closed lists -/

/-- `m` lies in every finite list that contains the sources and is closed under `edge`. -/
def LeastC (src : ℕ → Prop) (edge : ℕ → ℕ → Prop) (m : ℕ) : Prop :=
  ∀ V : List ℕ, (∀ k, src k → k ∈ V) → (∀ k ∈ V, ∀ n, edge k n → n ∈ V) → m ∈ V

theorem leastC_iff (T : Tables I) (s : Finset (Move I)) {src : ℕ → Prop}
    {edge : ℕ → ℕ → Prop} (hsrc : ∀ m, src m ↔ ∃ μ ∈ s, mcode ι μ = m)
    (hedge : ∀ k n, edge k n ↔ ∃ μ ν, mcode ι μ = k ∧ mcode ι ν = n ∧ ν ∈ deps T μ) (m : ℕ) :
    LeastC src edge m ↔ ∃ μ ∈ cl T s, mcode ι μ = m := by
  constructor
  · intro h
    have := h ((cl T s).toList.map (mcode ι)) (fun k hk => ?_) (fun k hk n hn => ?_)
    · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp this
      exact ⟨μ, Finset.mem_toList.mp hμ, rfl⟩
    · obtain ⟨μ, hμ, rfl⟩ := (hsrc k).mp hk
      exact List.mem_map.mpr ⟨μ, Finset.mem_toList.mpr (subset_cl T s hμ), rfl⟩
    · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hk
      obtain ⟨μ', ν, he, rfl, hν⟩ := (hedge _ n).mp hn
      obtain rfl := mcode_injective ι he
      exact List.mem_map.mpr ⟨ν, Finset.mem_toList.mpr
        (deps_sub_cl T s (Finset.mem_toList.mp hμ) hν), rfl⟩
  · rintro ⟨μ, hμ, rfl⟩ V hV1 hV2
    obtain ⟨n, hn⟩ := mem_cl.mp hμ
    induction n generalizing μ with
    | zero => exact hV1 _ ((hsrc _).mpr ⟨μ, hn, rfl⟩)
    | succ n ih =>
      simp only [clIter, clStep, Finset.mem_union, Finset.mem_biUnion] at hn
      rcases hn with hn | ⟨ν, hν, hμν⟩
      · exact ih μ (mem_cl.mpr ⟨n, hn⟩) hn
      · exact hV2 _ (ih ν (mem_cl.mpr ⟨n, hν⟩) hν) _ ((hedge _ _).mpr ⟨ν, μ, rfl, rfl, hμν⟩)

/-! ## Sorted lists of codes -/

/-- `L` is sorted by `lt`, index by index. -/
def SortedIdx (lt : ℕ → ℕ → Prop) (L : List ℕ) : Prop :=
  ∀ i j, i < j → j < L.length → ∃ u v, L[i]? = some u ∧ L[j]? = some v ∧ lt u v

theorem sortedIdx_iff (lt : ℕ → ℕ → Prop) (L : List ℕ) : SortedIdx lt L ↔ L.Pairwise lt := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    obtain ⟨u, v, hu, hv, h⟩ := h i j hij hj
    rw [List.getElem?_eq_getElem hi, Option.some_inj] at hu
    rw [List.getElem?_eq_getElem hj, Option.some_inj] at hv
    rw [hu, hv]; exact h
  · intro h i j hij hj
    exact ⟨_, _, List.getElem?_eq_getElem (hij.trans hj), List.getElem?_eq_getElem hj,
      h i j (hij.trans hj) hj hij⟩

theorem exists_sorted (V : Finset (Move I)) :
    ∃ l : List (Move I), l.Pairwise mlt ∧ ∀ μ, μ ∈ l ↔ μ ∈ V := by
  classical
  induction h : V.card generalizing V with
  | zero => exact ⟨[], List.Pairwise.nil, fun μ => by simp [Finset.card_eq_zero.mp h]⟩
  | succ n ih =>
    have hV : V.Nonempty := Finset.card_pos.mp (by omega)
    set μ₀ := minMove V hV
    have hm := minMove_mem V hV
    obtain ⟨l, hl, hmem⟩ := ih (V.erase μ₀) (by rw [Finset.card_erase_of_mem hm]; omega)
    refine ⟨μ₀ :: l, List.pairwise_cons.mpr ⟨fun ν hν => ?_, hl⟩, fun μ => ?_⟩
    · obtain ⟨hne, hνV⟩ := Finset.mem_erase.mp ((hmem ν).mp hν)
      rcases mlt_total μ₀ ν with h | h | h
      · exact h
      · exact absurd h.symm hne
      · exact absurd h (not_lt_minMove V hV hνV)
    · rw [List.mem_cons, hmem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨-, h⟩)
        · exact hm
        · exact h
      · intro h
        by_cases he : μ = μ₀
        · exact Or.inl he
        · exact Or.inr ⟨he, h⟩

theorem exists_map_mcode {L : List ℕ} (h : ∀ m ∈ L, ∃ μ, mcode ι μ = m) :
    ∃ l : List (Move I), L = l.map (mcode ι) := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons m L ih =>
    obtain ⟨μ, rfl⟩ := h m List.mem_cons_self
    obtain ⟨l, rfl⟩ := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    exact ⟨μ :: l, rfl⟩

end Ess

/-! ## The start of the game of a group -/

section Start

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

/-- The test-reading moves `Sl ℓ` on codes; `i₀` is the code of the least coordinate. -/
def SlC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ m : ℕ) : Prop :=
  m = Nat.pair i₀ ℓ ∨ ∃ j, grpC D ℓ j ∧ ∃ k < D.prec j, digDepC O k m

theorem slC_iff (P : Setup I) {D : HitData} (hD : D.Agrees P) {O : Oracle}
    (hO1 : O 1 = digitCode ι P.R) (ℓ m : ℕ) :
    SlC D (ι P.i₀) O ℓ m ↔ ∃ μ ∈ P.Sl ℓ, mcode ι μ = m := by
  unfold SlC
  simp only [digDepC_iff ι P.R hO1, grpC_iff hD, hD.prec, Setup.Sl, Finset.mem_insert,
    Finset.mem_biUnion, Finset.mem_range, P.mem_digitDeps_iff]
  constructor
  · rintro (rfl | ⟨j, hj, k, hk, ν, rfl, hν⟩)
    · exact ⟨(P.i₀, ℓ), Or.inl rfl, rfl⟩
    · exact ⟨ν, Or.inr ⟨j, hj, k, hk, hν⟩, rfl⟩
  · rintro ⟨μ, (rfl | ⟨j, hj, k, hk, hν⟩), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, k, hk, μ, rfl, hν⟩

/-- The leaf of the game of a group on codes: no hit. -/
def leafT (D : HitData) (O : Oracle) (ℓ : ℕ) (a : Asg) : Prop := ¬ termC D O ℓ a

/-- From the sorted list of the moves of the game, the coded game decides `AvoidStart`. -/
theorem codedStart_iff (P : Setup I) {D : HitData} (hD : D.Agrees P) (T : Tables I) (ℓ : ℕ)
    (y : ℝ × ℝ) {O : Oracle} (hO0 : O 0 = rowCode ι T) (hO1 : O 1 = digitCode ι P.R)
    (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (l : List (Move I)) (hl : l.Pairwise mlt) (hmem : ∀ μ, μ ∈ l ↔ μ ∈ P.U T ℓ) :
    (codedGame (leafT D) O).win (ℓ, l.map (mcode ι), []) ↔ P.AvoidStart T ℓ y := by
  have hgood : GoodSt ι (P.U T ℓ) ℓ (ℓ, l.map (mcode ι), []) :=
    ⟨rfl, l, rfl, hl, fun μ h => (hmem μ).mp h, fun μ hμ hμl => absurd ((hmem μ).mpr hμ) hμl,
      fun μ _ ⟨s, hs⟩ => by simp at hs, fun p hp => by simp at hp⟩
  rw [codedGame_win_iff ι T (P.U T ℓ) (cl_closed T _) ℓ (P.term ℓ y) (fun _ => ∅) hO0 ?_ _ hgood]
  · have hU : (P.U T ℓ).filter (fun μ => mcode ι μ ∈ l.map (mcode ι)) = P.U T ℓ := by
      rw [filter_map_mcode ι (fun μ h => (hmem μ).mp h)]
      ext μ; rw [List.mem_toFinset, hmem]
    simp only [hU, overlay_nil]
    rfl
  · intro a hcov hf
    exact not_congr (termC_iff ι P hD y _ hO1 hO2 hO3 hO4 (cons_overlay ι hf) ℓ
      fun ν hν => hcov ν (subset_cl T _ hν))

/-- The sorted list of the moves of the game of group `ℓ`, on codes. -/
def StartC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ : ℕ) (L : List ℕ) : Prop :=
  SortedIdx (mltC O) L ∧ ∀ m, m ∈ L ↔ LeastC (SlC D i₀ O ℓ) (depC O) m

/-- **`AvoidStart` on codes.** -/
theorem avoidStart_iff_coded (P : Setup I) {D : HitData} (hD : D.Agrees P) (T : Tables I)
    (ℓ : ℕ) (y : ℝ × ℝ) {O : Oracle} (hO0 : O 0 = rowCode ι T) (hO1 : O 1 = digitCode ι P.R)
    (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (hO5 : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i') :
    P.AvoidStart T ℓ y ↔
      ∃ L, StartC D (ι P.i₀) O ℓ L ∧ (codedGame (leafT D) O).win (ℓ, L, []) := by
  have hleast : ∀ m, LeastC (SlC D (ι P.i₀) O ℓ) (depC O) m ↔ ∃ μ ∈ P.U T ℓ, mcode ι μ = m :=
    leastC_iff ι T (P.Sl ℓ) (slC_iff ι P hD hO1 ℓ) (depC_iff' ι T hO0)
  have hpw : ∀ l : List (Move I), SortedIdx (mltC O) (l.map (mcode ι)) ↔ l.Pairwise mlt := by
    intro l
    rw [sortedIdx_iff, List.pairwise_map]
    simp only [mltC_iff ι hO5]
  constructor
  · intro h
    obtain ⟨l, hl, hmem⟩ := exists_sorted (P.U T ℓ)
    refine ⟨l.map (mcode ι), ⟨(hpw l).mpr hl, fun m => ?_⟩,
      (codedStart_iff ι P hD T ℓ y hO0 hO1 hO2 hO3 hO4 l hl hmem).mpr h⟩
    rw [hleast, List.mem_map]
    simp only [hmem]
  · rintro ⟨L, ⟨hs, hm⟩, hw⟩
    obtain ⟨l, rfl⟩ := exists_map_mcode ι fun m h' => by
      obtain ⟨μ, -, rfl⟩ := (hleast m).mp ((hm m).mp h')
      exact ⟨μ, rfl⟩
    have hmem : ∀ μ, μ ∈ l ↔ μ ∈ P.U T ℓ := by
      intro μ
      rw [← List.mem_map_of_injective (mcode_injective ι), hm, hleast]
      constructor
      · rintro ⟨μ', hμ', he⟩; rwa [← mcode_injective ι he]
      · intro h; exact ⟨μ, h, rfl⟩
    exact (codedStart_iff ι P hD T ℓ y hO0 hO1 hO2 hO3 hO4 l ((hpw l).mp hs) hmem).mp hw

end Start

/-! ## Arithmeticity -/

section Arith

theorem arith_functional : ArithOn fun (_ : Oracle) (a : Asg) => Functional a := by
  unfold Functional
  arith

theorem arith_essC (i : ℕ) :
    ArithOn fun O (p : ℕ × ℕ) => EssC (O i) (fun a => encode (p.1, a)) p.2 := by
  have hf : ∀ {α : Type} [Primcodable α] {a : α → Asg}, Primrec a →
      ArithOn fun (_ : Oracle) x => Functional (a x) := fun ha => arith_functional.comp ha
  have hm : Primrec fun a : Asg => a.map Prod.fst := Primrec.list_map Primrec.id
    (Primrec.fst.comp Primrec.snd)
  have hm' : ∀ {α : Type} [Primcodable α] {a : α → Asg}, Primrec a →
      Primrec fun x => (a x).map Prod.fst := fun ha => hm.comp ha
  unfold EssC
  arith [hf, hm']

theorem arith_depC : ArithOn fun O (p : ℕ × ℕ) => depC O p.1 p.2 := arith_essC 0

theorem arith_digDepC : ArithOn fun O (p : ℕ × ℕ) => digDepC O p.1 p.2 := arith_essC 1

theorem arith_mltC : ArithOn fun O (p : ℕ × ℕ) => mltC O p.1 p.2 := by
  have h1 : Primrec fun p : ℕ × ℕ => (Nat.unpair p.1).1 := Primrec.fst.comp (Primrec.unpair.comp
    Primrec.fst)
  have h2 : Primrec fun p : ℕ × ℕ => (Nat.unpair p.2).1 := Primrec.fst.comp (Primrec.unpair.comp
    Primrec.snd)
  have h3 : Primrec fun p : ℕ × ℕ => (Nat.unpair p.1).2 := Primrec.snd.comp (Primrec.unpair.comp
    Primrec.fst)
  have h4 : Primrec fun p : ℕ × ℕ => (Nat.unpair p.2).2 := Primrec.snd.comp (Primrec.unpair.comp
    Primrec.snd)
  exact ArithOn.or (ArithOn.mem 5 (Primrec₂.natPair.comp h1 h2))
    (ArithOn.and (ArithOn.eq h1 h2) (ArithOn.lt h3 h4))

theorem arith_leastC {α : Type} [Primcodable α] {src : Oracle → α → ℕ → Prop}
    {edge : Oracle → α → ℕ → ℕ → Prop}
    (hs : ArithOn fun O (p : α × ℕ) => src O p.1 p.2)
    (he : ArithOn fun O (p : α × ℕ × ℕ) => edge O p.1 p.2.1 p.2.2) :
    ArithOn fun O (p : α × ℕ) => LeastC (src O p.1) (edge O p.1) p.2 := by
  have hs' : ∀ {β : Type} [Primcodable β] {f : β → α} {g : β → ℕ}, Primrec f → Primrec g →
      ArithOn fun O x => src O (f x) (g x) := fun hf hg => hs.comp (Primrec.pair hf hg)
  have he' : ∀ {β : Type} [Primcodable β] {f : β → α} {g h : β → ℕ}, Primrec f → Primrec g →
      Primrec h → ArithOn fun O x => edge O (f x) (g x) (h x) :=
    fun hf hg hh => he.comp (Primrec.pair hf (Primrec.pair hg hh))
  unfold LeastC
  arith [hs', he']

theorem arith_sortedIdx {α : Type} [Primcodable α] {lt : Oracle → α → ℕ → ℕ → Prop}
    (h : ArithOn fun O (p : α × ℕ × ℕ) => lt O p.1 p.2.1 p.2.2) :
    ArithOn fun O (p : α × List ℕ) => SortedIdx (lt O p.1) p.2 := by
  have h' : ∀ {β : Type} [Primcodable β] {f : β → α} {g k : β → ℕ}, Primrec f → Primrec g →
      Primrec k → ArithOn fun O x => lt O (f x) (g x) (k x) :=
    fun hf hg hh => h.comp (Primrec.pair hf (Primrec.pair hg hh))
  unfold SortedIdx
  arith [h']

variable {D : HitData} (hD : D.Prim)
include hD

theorem arith_slC (i₀ : ℕ) : ArithOn fun O (p : ℕ × ℕ) => SlC D i₀ O p.1 p.2 := by
  have hbs := hD.bs
  have hpr := hD.prec
  have hd : ∀ {β : Type} [Primcodable β] {f g : β → ℕ}, Primrec f → Primrec g →
      ArithOn fun O x => digDepC O (f x) (g x) := fun hf hg => arith_digDepC.comp (Primrec.pair hf hg)
  unfold SlC grpC
  arith [hbs, hpr, hd, primrec_Nk']

theorem arith_startC (i₀ : ℕ) : ArithOn fun O (p : ℕ × List ℕ) => StartC D i₀ O p.1 p.2 := by
  have h1 : ArithOn fun O (p : ℕ × List ℕ) => SortedIdx (mltC O) p.2 :=
    (arith_sortedIdx (α := Unit) (lt := fun O _ m m' => mltC O m m')
      (arith_mltC.comp (Primrec.snd))).comp (Primrec.pair (Primrec.const ()) Primrec.snd)
  have h2 : ArithOn fun O (p : ℕ × ℕ) => LeastC (SlC D i₀ O p.1) (depC O) p.2 :=
    arith_leastC (src := fun O ℓ m => SlC D i₀ O ℓ m) (edge := fun O _ k n => depC O k n)
      (arith_slC hD i₀) (arith_depC.comp Primrec.snd)
  have h2' : ∀ {β : Type} [Primcodable β] {f g : β → ℕ}, Primrec f → Primrec g →
      ArithOn fun O x => LeastC (SlC D i₀ O (f x)) (depC O) (g x) :=
    fun hf hg => h2.comp (Primrec.pair hf hg)
  unfold StartC
  exact ArithOn.and h1 (by arith [h2'])

theorem arith_leafT : ArithOn fun O (p : ℕ × Asg) => leafT D O p.1 p.2 :=
  (arith_termC hD).not

/-- **`AvoidStart` is arithmetical** on codes, uniformly in the oracles. -/
theorem arith_avoidStartC (i₀ : ℕ) : ArithOn fun O (ℓ : ℕ) =>
    ∃ L, StartC D i₀ O ℓ L ∧ (codedGame (leafT D) O).win (ℓ, L, []) := by
  have hw := (arithGame_codedGame (arith_leafT hD)).win
  have hw' : ∀ {β : Type} [Primcodable β] {f : β → ℕ} {g : β → List ℕ}, Primrec f →
      Primrec g → ArithOn fun O x => (codedGame (leafT D) O).win (f x, g x, []) :=
    fun hf hg => hw.comp (Primrec.pair hf (Primrec.pair hg (Primrec.const [])))
  have hs' : ∀ {β : Type} [Primcodable β] {f : β → ℕ} {g : β → List ℕ}, Primrec f →
      Primrec g → ArithOn fun O x => StartC D i₀ O (f x) (g x) :=
    fun hf hg => (arith_startC hD i₀).comp (Primrec.pair hf hg)
  arith [hw', hs']

end Arith

end E1154.CTM
