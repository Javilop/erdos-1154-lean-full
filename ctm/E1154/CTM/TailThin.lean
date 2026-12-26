import E1154.CTM.IterandThin
import E1154.Game

/-!
# Lemma `thin` for tables (WP3, for TailGeneric)

In table form, the tree of the iteration at a coordinate `i` is read off from ground tables
along the history of the earlier coordinates: given a path `y` (only its values at coordinates
`< i` matter), the tree at `i` is

  `coordTree enc T i y = {(S₀, …, S_{k-1}) coded by enc | S_l ∈ T.offer (i,l) (y, S₀ … S_{l-1})}`.

This file proves the paper's Lemma `thin` at this level: if the tree of `T` at `i` is a
condition and `T'` is a thinning of `T` whose loss against `T` is `o(B_k)`
(`LossBound T T' ε`, `LittleO ε`), then the tree of `T'` at `i` is a condition, along every
history of the earlier coordinates that is legal for `T'` (`coordTree_thin`). It reduces to
WP3's one-coordinate `thin_isCond` (`IterandThin`).
- The successor family at a node is the offer of `T`, coded (`succF_coordTree`).
- The width behind the norm is the width of the offer (`wdOf_image`).
- The loss bound, stated for legal paths, applies at a node because a history legal below a
  move extends to a legal path (core `Arena.extend`), and offers depend only on earlier moves.

Search record (26 Dec 2026): core `Tables` (`Tables`, `Thinning`, `LossBound`, `LittleO`),
`Arena.extend`, `Based.eq`, `Game.mlt_trans`; WP2's `IterandTree` (`IsTree`, `IsCond`, `succF`)
and `IterandNorm` (`paperNorm`, `allOpts`); WP3's `IterandThin`. Mathlib: `List.getD`,
`List.take_take`, `List.prefix_iff_eq_take`, `List.map_injective_iff`. New: everything below.
-/

open Finset Erdos1154

namespace E1154.CTM.Iterand

variable {I : Type} [LinearOrder I]

/-- The history `y` with the options `s` on coordinate `i` (levels `< |s|`). -/
def rowPath (y : Path I) (i : I) (s : List Opt) : Path I :=
  fun μ => if μ.1 = i then s.getD μ.2 (y μ) else y μ

/-- The tree at coordinate `i` read off from the tables `T` along the history `y`, as a tree
of codes of options. -/
def coordTree (enc : Finset ℕ → ℕ) (T : Tables I) (i : I) (y : Path I) : Set (List ℕ) :=
  {t | ∃ s : List Opt, t = s.map enc ∧ ∀ k (h : k < s.length), s[k] ∈ T.offer (i, k) (rowPath y i s)}

theorem mlt_iff' {ν μ : Move I} : mlt ν μ ↔ ν.1 < μ.1 ∨ (ν.1 = μ.1 ∧ ν.2 < μ.2) :=
  Prod.lex_def

/-- The offer at `(i,k)` sees only the first `k` options on coordinate `i`. -/
theorem offer_rowPath_congr (T : Tables I) (y : Path I) (i : I) {k : ℕ} {s₁ s₂ : List Opt}
    (h : s₁.take k = s₂.take k) :
    T.offer (i, k) (rowPath y i s₁) = T.offer (i, k) (rowPath y i s₂) := by
  refine (T.based (i, k)).eq fun ν hν => ?_
  rcases mlt_iff'.mp hν with h1 | ⟨h1, h2⟩
  · simp [rowPath, ne_of_lt h1]
  · simp only [rowPath, h1, if_true]
    have e1 : s₁.getD ν.2 (y ν) = (s₁.take k).getD ν.2 (y ν) := by
      simp [List.getD_eq_getElem?_getD, h2]
    have e2 : s₂.getD ν.2 (y ν) = (s₂.take k).getD ν.2 (y ν) := by
      simp [List.getD_eq_getElem?_getD, h2]
    rw [e1, e2, h]

theorem take_append_single_of_le {s : List Opt} {S : Opt} {k : ℕ} (hk : k ≤ s.length) :
    (s ++ [S]).take k = s.take k := List.take_append_of_le_length hk

section Tree

variable (enc : Finset ℕ → ℕ) (henc : Function.Injective enc)

theorem mem_allOpts_of_isOpt {k : ℕ} {S : Opt} (h : IsOpt k S) : S ∈ allOpts k := by
  unfold allOpts
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw => ?_, h.2⟩
  exact Finset.mem_range.mpr (h.1 w hw)

/-- Extending a node of the tree by an offered option. -/
theorem snoc_mem_coordTree {T : Tables I} {i : I} {y : Path I} {s : List Opt}
    (hs : ∀ k (h : k < s.length), s[k] ∈ T.offer (i, k) (rowPath y i s)) {S : Opt}
    (hS : S ∈ T.offer (i, s.length) (rowPath y i s)) :
    ∀ k (h : k < (s ++ [S]).length), (s ++ [S])[k] ∈ T.offer (i, k) (rowPath y i (s ++ [S])) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k s.length with h | h
  · rw [List.getElem_append_left h, offer_rowPath_congr T y i
      (s₂ := s) (by rw [take_append_single_of_le h.le])]
    exact hs k h
  · have hk' : k = s.length := by omega
    subst hk'
    rw [List.getElem_append_right (le_refl _), offer_rowPath_congr T y i
      (s₂ := s) (by rw [take_append_single_of_le le_rfl])]
    simpa using hS

theorem coordTree_isTree (T : Tables I) (i : I) (y : Path I) :
    (paperNorm enc henc).IsTree (coordTree enc T i y) where
  nil_mem := ⟨[], rfl, fun k h => by simp at h⟩
  prefix_mem := by
    rintro t' t ⟨s, rfl, hs⟩ ht
    refine ⟨s.take t'.length, ?_, fun k hk => ?_⟩
    · rw [List.map_take]; exact List.prefix_iff_eq_take.mp ht
    · simp only [List.length_take] at hk
      have hk' : k < s.length := by omega
      have hkm : k < t'.length := by omega
      rw [List.getElem_take, offer_rowPath_congr T y i (s₂ := s)
        (by rw [List.take_take, Nat.min_eq_left hkm.le])]
      exact hs k hk'
  full := by
    rintro t ⟨s, rfl, hs⟩ k hk
    rw [List.length_map] at hk
    rw [List.getElem_map]
    exact Finset.mem_image_of_mem enc (mem_allOpts_of_isOpt (T.isOpt _ _ _ (hs k hk)))
  succ := by
    rintro t ⟨s, rfl, hs⟩
    obtain ⟨S, hS⟩ := T.nonempty (i, s.length) (rowPath y i s)
    exact ⟨enc S, s ++ [S], by simp, snoc_mem_coordTree hs hS⟩

include henc in
/-- The successor family at a node is the coded offer of `T`. -/
theorem succF_coordTree {T : Tables I} {i : I} {y : Path I} {s : List Opt}
    (hs : ∀ k (h : k < s.length), s[k] ∈ T.offer (i, k) (rowPath y i s)) :
    (paperNorm enc henc).succF (coordTree enc T i y) (s.map enc) =
      (T.offer (i, s.length) (rowPath y i s)).image enc := by
  ext o
  rw [CappedNorm.mem_succF, Finset.mem_image]
  constructor
  · rintro ⟨-, s', he, hs'⟩
    have hl : s'.length = s.length + 1 := by
      have := congrArg List.length he
      simp at this; omega
    have htake : s'.take s.length = s := by
      have := congrArg (List.take s.length) he
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
        ← List.map_take] at this
      exact (List.map_injective_iff.mpr henc this).symm
    refine ⟨s'[s.length]'(by omega), ?_, ?_⟩
    · have := hs' s.length (by omega)
      rwa [offer_rowPath_congr T y i (s₂ := s) (by rw [htake, List.take_of_length_le le_rfl])]
        at this
    · have h1 : (s.map enc ++ [o])[s.length]? = some o := by
        rw [List.getElem?_append_right (by simp)]; simp
      have h2 : (s'.map enc)[s.length]? = some (enc (s'[s.length]'(by omega))) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [he, h2] at h1
      exact Option.some.inj h1
  · rintro ⟨S, hS, rfl⟩
    refine ⟨?_, s ++ [S], by simp, snoc_mem_coordTree hs hS⟩
    rw [List.length_map]
    exact Finset.mem_image_of_mem enc (mem_allOpts_of_isOpt (T.isOpt _ _ _ hS))

include henc in
/-- The width behind the norm of a coded family of options of level `k`. -/
theorem wdOf_image {k : ℕ} {F : Finset Opt} (hF : ∀ S ∈ F, IsOpt k S) :
    wdOf enc k (F.image enc) = wd k F := by
  unfold wdOf
  congr 1
  ext S
  unfold optsIn
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, S', hS', he⟩
    rwa [← henc he]
  · intro hS
    exact ⟨mem_allOpts_of_isOpt (hF S hS), S, hS, rfl⟩

end Tree

theorem littleOB_of_littleO {ε : ℕ → ℕ} (h : LittleO ε) : LittleOB ε := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun k _ => by simp⟩
  · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h n hn)
    exact ⟨K, hK⟩

/-- **Lemma `thin` for tables.** If the tree of `T` at coordinate `i` along the history `y` is
a condition, `T'` is a thinning of `T` with loss `o(B_k)`, and `y` is legal for `T'` below
coordinate `i`, then the tree of `T'` at `i` along `y` is a condition. -/
theorem coordTree_thin [WellFoundedLT I] (enc : Finset ℕ → ℕ) (henc : Function.Injective enc) {T T' : Tables I}
    (hth : Thinning T T') {ε : ℕ → ℕ} (hε : LittleO ε) (hloss : LossBound T T' ε) (i : I)
    (y : Path I) (hy : ∀ ν : Move I, ν.1 < i → y ν ∈ T'.offer ν y)
    (hT : (paperNorm enc henc).IsCond (coordTree enc T i y)) :
    (paperNorm enc henc).IsCond (coordTree enc T' i y) := by
  have hsub : coordTree enc T' i y ⊆ coordTree enc T i y := by
    rintro t ⟨s, rfl, hs⟩
    exact ⟨s, rfl, fun k hk => hth _ _ (hs k hk)⟩
  refine thin_isCond enc henc hT (coordTree_isTree enc henc T' i y) hsub
    (littleOB_of_littleO hε) ?_
  rintro t ⟨s, rfl, hs⟩
  have hsT : ∀ k (h : k < s.length), s[k] ∈ T.offer (i, k) (rowPath y i s) :=
    fun k hk => hth _ _ (hs k hk)
  rw [List.length_map, succF_coordTree enc henc hsT, succF_coordTree enc henc hs,
    wdOf_image enc henc (k := s.length) (F := T.offer (i, s.length) (rowPath y i s))
      (fun S hS => T.isOpt _ _ S hS),
    wdOf_image enc henc (k := s.length) (F := T'.offer (i, s.length) (rowPath y i s))
      (fun S hS => T'.isOpt _ _ S hS)]
  -- a legal path agreeing with the history below the move `(i, |s|)`
  set z := rowPath y i s
  have hok : ∀ ν ∈ {ν : Move I | mlt ν (i, s.length)}, ∀ y' : Path I,
      (∀ j ∈ {ν : Move I | mlt ν (i, s.length)}, z j = y' j) → z ν ∈ T'.offer ν y' := by
    intro ν hν y' hy'
    have e : T'.offer ν y' = T'.offer ν z :=
      (T'.based ν).eq fun ρ hρ => (hy' ρ (mlt_trans hρ hν)).symm
    rw [e]
    rcases mlt_iff'.mp hν with h1 | ⟨h1, h2⟩
    · have hz : z ν = y ν := by simp [z, rowPath, ne_of_lt h1]
      have e2 : T'.offer ν z = T'.offer ν y := (T'.based ν).eq fun ρ hρ => by
        have : ρ.1 < i := by
          rcases mlt_iff'.mp hρ with h | ⟨h, -⟩
          · exact lt_trans h h1
          · rw [h]; exact h1
        simp [z, rowPath, ne_of_lt this]
      rw [hz, e2]
      exact hy ν h1
    · have hν' : ν = (i, ν.2) := Prod.ext h1 rfl
      have hz : z ν = s[ν.2]'h2 := by
        simp [z, rowPath, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rw [hz]
      have := hs ν.2 h2
      rwa [← hν'] at this
  obtain ⟨x, hx, hxz⟩ := Arena.extend mlt_wf T'.based T'.nonempty _ z hok
  have hagree : ∀ ρ, mlt ρ (i, s.length) → x ρ = z ρ := fun ρ hρ => (hxz ρ hρ).symm
  have e1 : T.offer (i, s.length) z = T.offer (i, s.length) x :=
    ((T.based _).eq hagree).symm
  have e2 : T'.offer (i, s.length) z = T'.offer (i, s.length) x :=
    ((T'.based _).eq hagree).symm
  rw [e1, e2]
  exact hloss (i, s.length) x hx

end E1154.CTM.Iterand
