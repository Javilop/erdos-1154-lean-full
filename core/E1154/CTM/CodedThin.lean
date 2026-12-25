import E1154.CTM.CodedClosure

/-!
# The row code of a thinning (WP5)

`thin T ℓ y` changes the offer at the moves `μ` of the game of group `ℓ` above level `ℓ` where
Avoid does not win: it keeps the selections after which Avoid loses. Its row code is described
here from the row code of `T`, the digit code, the cuts of `y`, the line graph and the
index oracles (`thinRowC_iff`), and the description is uniformly arithmetical
(`arith_thinRowC`).

A row of the thinning at `μ` and a piece `a` has value `F` iff for every functional piece `b`
whose keys are the codes of `before T ℓ μ` and which is compatible with `a`, the coded value
`ThinValC` at `b` is `F`. `ThinValC` runs the coded game of the group (`CodedGame`) from the
position after the moves below `μ`, for the condition and for each selection.

Oracles: as in `CodedClosure`, and `6` the range of `ι` (`m ∈ O 6 ↔ ∃ i, ι i = m`).

Search record: core `Process.lean` (`thinOffer`, `phi`, `AW`, `before`) is used as it is;
the rest is new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

section Thin

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

theorem overlay_eq_of_cons {x : Path I} {b : Asg} (h : Cons ι b x) : overlay ι x b = x := by
  funext μ
  unfold overlay
  cases hs : alook (mcode ι μ) b with
  | none => rfl
  | some s =>
    have := h _ (alook_mem hs) μ rfl
    simp only at this ⊢
    rw [← this, fdec_fcode]

theorem cons_append {a b : Asg} {x : Path I} : Cons ι (b ++ a) x ↔ Cons ι b x ∧ Cons ι a x := by
  unfold Cons
  simp only [List.mem_append]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp

theorem assigned_of_mem_keys {a : Asg} {μ : Move I} (h : mcode ι μ ∈ a.map Prod.fst) :
    Assigned ι a μ := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  exact ⟨p.2, by rw [← he]; exact hp⟩

theorem mem_keys_of_assigned {a : Asg} {μ : Move I} (h : Assigned ι a μ) :
    mcode ι μ ∈ a.map Prod.fst := by
  obtain ⟨s, hs⟩ := h
  exact List.mem_map.mpr ⟨_, hs, rfl⟩

/-! ## Sorted lists split at a member -/

theorem mlt_asymm {μ ν : Move I} (h : mlt μ ν) : ¬ mlt ν μ := fun h' =>
  mlt_irrefl _ (mlt_trans h h')

theorem sorted_split {l : List (Move I)} (hl : l.Pairwise mlt) {i : ℕ} {μ : Move I}
    (hi : l[i]? = some μ) (ν : Move I) :
    (ν ∈ l.take i ↔ ν ∈ l ∧ mlt ν μ) ∧ (ν ∈ l.drop i ↔ ν ∈ l ∧ ¬ mlt ν μ) ∧
      (ν ∈ l.drop (i + 1) ↔ ν ∈ l ∧ mlt μ ν) := by
  obtain ⟨hlen, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have hdrop : l.drop i = μ :: l.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlen, hget]
  have hsplit := List.take_append_drop i l
  have hpw : (l.take i ++ l.drop i).Pairwise mlt := by rw [hsplit]; exact hl
  rw [List.pairwise_append, hdrop, List.pairwise_cons] at hpw
  obtain ⟨-, ⟨hμr, -⟩, h3⟩ := hpw
  have hmem : ν ∈ l ↔ ν ∈ l.take i ∨ ν = μ ∨ ν ∈ l.drop (i + 1) := by
    conv_lhs => rw [← hsplit]
    rw [List.mem_append, hdrop, List.mem_cons]
  have ht : ν ∈ l.take i → mlt ν μ := fun h => h3 ν h μ List.mem_cons_self
  refine ⟨⟨fun h => ⟨List.mem_of_mem_take h, ht h⟩, fun ⟨h1, h2⟩ => ?_⟩,
    ⟨fun h => ⟨List.mem_of_mem_drop h, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩,
    ⟨fun h => ⟨List.mem_of_mem_drop h, hμr ν h⟩, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rcases (hmem.mp h1) with h | rfl | h
    · exact h
    · exact absurd h2 (mlt_irrefl _)
    · exact absurd h2 (mlt_asymm (hμr ν h))
  · rw [hdrop] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact mlt_irrefl _
    · exact mlt_asymm (hμr ν h)
  · rcases (hmem.mp h1) with h | rfl | h
    · exact absurd (ht h) h2
    · rw [hdrop]; exact List.mem_cons_self
    · rw [hdrop]; exact List.mem_cons_of_mem _ h
  · rcases (hmem.mp h1) with h | rfl | h
    · exact absurd (ht h) (mlt_asymm h2)
    · exact absurd h2 (mlt_irrefl _)
    · exact h

theorem sorted_index_unique {l : List (Move I)} (hl : l.Pairwise mlt) {i j : ℕ} {μ : Move I}
    (hi : l[i]? = some μ) (hj : l[j]? = some μ) : i = j := by
  obtain ⟨hil, hig⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjl, hjg⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.pairwise_iff_getElem] at hl
  rcases lt_trichotomy i j with h | h | h
  · have := hl i j hil hjl h; rw [hig, hjg] at this; exact absurd this (mlt_irrefl _)
  · exact h
  · have := hl j i hjl hil h; rw [hig, hjg] at this; exact absurd this (mlt_irrefl _)

theorem getElem?_map_mcode {l : List (Move I)} {i : ℕ} {μ : Move I} :
    (l.map (mcode ι))[i]? = some (mcode ι μ) ↔ l[i]? = some μ := by
  rw [List.getElem?_map]
  constructor
  · intro h
    obtain ⟨ν, hν, he⟩ := Option.map_eq_some_iff.mp h
    rw [hν, mcode_injective ι he]
  · intro h; rw [h]; rfl

/-! ## Valid keys and compatible pieces -/

/-- `n` is the code of a move (oracle `6`: the range of `ι`). -/
def ValidC (O : Oracle) (n : ℕ) : Prop := (Nat.unpair n).1 ∈ O 6

theorem validC_iff {O : Oracle} (hO : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (n : ℕ) :
    ValidC O n ↔ ∃ μ, mcode ι μ = n := by
  unfold ValidC
  rw [hO]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(i, (Nat.unpair n).2), ?_⟩
    simp only [mcode, hi, Nat.pair_unpair]
  · rintro ⟨μ, rfl⟩
    exact ⟨μ.1, by simp [mcode]⟩

/-- A piece is functional on the codes of moves. -/
def FunctionalV (O : Oracle) (a : Asg) : Prop :=
  ∀ p ∈ a, ∀ q ∈ a, ValidC O p.1 → p.1 = q.1 → p.2 = q.2

theorem functionalV_of_cons {O : Oracle} (hO : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) {a : Asg}
    {x : Path I} (h : Cons ι a x) : FunctionalV O a := by
  intro p hp q hq hv he
  obtain ⟨μ, hμ⟩ := (validC_iff ι hO _).mp hv
  rw [← h p hp μ hμ, ← h q hq μ (hμ.trans he)]

theorem exists_cons_of_functionalV {O : Oracle} (hO : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) {a : Asg}
    (h : FunctionalV O a) : ∃ x : Path I, Cons ι a x := by
  refine ⟨overlay ι (fun _ => ∅) a, fun p hp μ hμ => ?_⟩
  obtain ⟨s, hs⟩ := alook_isSome (m := mcode ι μ) (s := p.2) (by rw [hμ]; exact hp)
  unfold overlay
  rw [hs, fcode_fdec]
  exact h _ (alook_mem hs) p hp ((validC_iff ι hO _).mpr ⟨μ, rfl⟩) hμ

/-! ## The value of the thinning on codes -/

/-- `n` codes a move of the game below the move with code `m` (`L` the sorted moves). -/
def BelowC (O : Oracle) (L : List ℕ) (m n : ℕ) : Prop := n ∈ L ∧ mltC O n m

/-- The keys of `b` are the codes of `before T ℓ μ`. -/
def KeysC (O : Oracle) (L : List ℕ) (m : ℕ) (b : Asg) : Prop :=
  ∀ n, n ∈ b.map Prod.fst ↔ (depC O m n ∨ BelowC O L m n)

/-- The condition of the thinning at the `i`-th move of the game. -/
def CondC (D : HitData) (O : Oracle) (ℓ : ℕ) (L : List ℕ) (m : ℕ) (b : Asg) (i : ℕ) : Prop :=
  L[i]? = some m ∧ ℓ < (Nat.unpair m).2 ∧ ¬ (codedGame (leafT D) O).win (ℓ, L.drop i, b)

/-- The coded value of the thinned offer at the move with code `m` and the piece `b`. -/
def ThinValC (D : HitData) (O : Oracle) (ℓ : ℕ) (L : List ℕ) (m : ℕ) (b : Asg) (F : ℕ) : Prop :=
  (∃ i, CondC D O ℓ L m b i ∧ ∀ s, s ∈ fdec F ↔ s ∈ fdec (olook (O 0) (encode (m, b))) ∧
      ¬ (codedGame (leafT D) O).win (ℓ, L.drop (i + 1), (m, s) :: b)) ∨
    ((¬ ∃ i, CondC D O ℓ L m b i) ∧ F = olook (O 0) (encode (m, b)))

theorem gcode_eq_iff_fdec (Y : Finset (Finset ℕ)) (F : ℕ) :
    gcode Y = F ↔ ∀ s, s ∈ fdec F ↔ fdec s ∈ Y := by
  constructor
  · rintro rfl s
    rw [← mem_gdec', gdec_gcode]
  · intro h
    rw [← gcode_gdec F]
    congr 1
    ext S
    rw [mem_gdec, h, fdec_fcode]

section Val

variable (P : Setup I) {D : HitData} (hD : D.Agrees P) (T : Tables I) (ℓ : ℕ) (y : ℝ × ℝ)
  {O : Oracle} (hO0 : O 0 = rowCode ι T) (hO1 : O 1 = digitCode ι P.R)
  (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
  (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
  (hO5 : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i')
include hD hO0 hO1 hO2 hO3 hO4

/-- The coded game from a good position, with base path `x`. -/
theorem win_good {x : Path I} (l' : List (Move I)) (a : Asg)
    (hg : GoodSt ι (P.U T ℓ) ℓ (ℓ, l'.map (mcode ι), a)) :
    (codedGame (leafT D) O).win (ℓ, l'.map (mcode ι), a) ↔
      P.AW T ℓ y l'.toFinset (overlay ι x a) := by
  have hg' := hg
  obtain ⟨-, l'', he, -, hsub, -⟩ := hg'
  have hl' : l' = l'' := List.map_injective_iff.mpr (mcode_injective ι) he
  subst hl'
  rw [codedGame_win_iff ι T (P.U T ℓ) (cl_closed T _) ℓ (P.term ℓ y) x hO0 ?_ _ hg]
  · simp only [filter_map_mcode ι hsub]
    rfl
  · intro a' hcov hf
    exact not_congr (termC_iff ι P hD y _ hO1 hO2 hO3 hO4 (cons_overlay ι hf) ℓ
      fun ν hν => hcov ν (subset_cl T _ hν))

include hO5

/-- **The value of the thinning on codes.** -/
theorem thinValC_iff (l : List (Move I)) (hl : l.Pairwise mlt)
    (hmem : ∀ ν, ν ∈ l ↔ ν ∈ P.U T ℓ) (μ : Move I) {b : Asg} (hf : Functional b)
    (hk : KeysC O (l.map (mcode ι)) (mcode ι μ) b) {x : Path I} (hx : Cons ι b x) (F : ℕ) :
    ThinValC D O ℓ (l.map (mcode ι)) (mcode ι μ) b F ↔ gcode (P.thinOffer T ℓ y μ x) = F := by
  classical
  have hG : olook (O 0) (encode (mcode ι μ, b)) = gcode (T.offer μ x) := by
    rw [hO0]
    exact olook_rowCode_deps ι T hx fun ν hν => assigned_of_mem_keys ι
      ((hk _).mpr (Or.inl ((depC_iff ι T hO0 μ _).mpr ⟨ν, rfl, hν⟩)))
  have hbelow : ∀ ν, BelowC O (l.map (mcode ι)) (mcode ι μ) (mcode ι ν) ↔
      ν ∈ P.U T ℓ ∧ mlt ν μ := by
    intro ν
    unfold BelowC
    rw [List.mem_map_of_injective (mcode_injective ι), mltC_iff ι hO5, hmem]
  -- keys of `b` below `μ` and not at or above
  have hnot : ∀ ν, ¬ mlt ν μ → ¬ Assigned ι b ν := by
    intro ν hν ha
    rcases (hk _).mp (mem_keys_of_assigned ι ha) with h | h
    · obtain ⟨ν', he, hd⟩ := (depC_iff ι T hO0 μ _).mp h
      rw [mcode_injective ι he] at hd
      exact hν (deps_lt T μ ν hd)
    · exact hν ((hbelow ν).mp h).2
  have hμb : mcode ι μ ∉ b.map Prod.fst := fun h =>
    hnot μ (mlt_irrefl _) (assigned_of_mem_keys ι h)
  have hgood1 : ∀ i, l[i]? = some μ → GoodSt ι (P.U T ℓ) ℓ (ℓ, (l.drop i).map (mcode ι), b) := by
    intro i hi
    refine ⟨rfl, l.drop i, rfl, hl.drop, fun ν h => (hmem ν).mp (List.mem_of_mem_drop h),
      fun ν hν hνd => ?_, fun ν hν => hnot ν ((sorted_split hl hi ν).2.1.mp hν).2, hf⟩
    have h1 : mlt ν μ := by
      by_contra h
      exact hνd ((sorted_split hl hi ν).2.1.mpr ⟨(hmem ν).mpr hν, h⟩)
    exact assigned_of_mem_keys ι ((hk _).mpr (Or.inr ((hbelow ν).mpr ⟨hν, h1⟩)))
  have hgood2 : ∀ i, l[i]? = some μ → ∀ s,
      GoodSt ι (P.U T ℓ) ℓ (ℓ, (l.drop (i + 1)).map (mcode ι), (mcode ι μ, s) :: b) := by
    intro i hi s
    refine ⟨rfl, l.drop (i + 1), rfl, hl.drop, fun ν h => (hmem ν).mp (List.mem_of_mem_drop h),
      fun ν hν hνd => ?_, fun ν hν ha => ?_, functional_cons hf hμb⟩
    · by_cases he : ν = μ
      · subst he; exact ⟨s, List.mem_cons_self⟩
      · have h1 : mlt ν μ := by
          rcases mlt_total ν μ with h | h | h
          · exact h
          · exact absurd h he
          · exact absurd ((sorted_split hl hi ν).2.2.mpr ⟨(hmem ν).mpr hν, h⟩) hνd
        obtain ⟨s', hs'⟩ := assigned_of_mem_keys ι ((hk _).mpr (Or.inr ((hbelow ν).mpr ⟨hν, h1⟩)))
        exact ⟨s', List.mem_cons_of_mem _ hs'⟩
    · have h2 := ((sorted_split hl hi ν).2.2.mp hν).2
      obtain ⟨s', hs'⟩ := ha
      rcases List.mem_cons.mp hs' with he | he
      · obtain ⟨h1, -⟩ := Prod.ext_iff.mp he
        rw [mcode_injective ι h1] at h2
        exact mlt_irrefl _ h2
      · exact hnot ν (mlt_asymm h2) ⟨s', he⟩
  have hfrom : ∀ i, l[i]? = some μ → (l.drop i).toFinset = fromM (P.U T ℓ) μ := by
    intro i hi
    ext ν
    rw [List.mem_toFinset, (sorted_split hl hi ν).2.1, hmem, fromM, Finset.mem_filter]
  have hafter : ∀ i, l[i]? = some μ → (l.drop (i + 1)).toFinset = afterM (P.U T ℓ) μ := by
    intro i hi
    ext ν
    rw [List.mem_toFinset, (sorted_split hl hi ν).2.2, hmem, afterM, Finset.mem_filter]
  have hcond : ∀ i, CondC D O ℓ (l.map (mcode ι)) (mcode ι μ) b i ↔
      l[i]? = some μ ∧ ℓ < μ.2 ∧ ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x := by
    intro i
    unfold CondC
    rw [getElem?_map_mcode, mcode_level]
    constructor
    · rintro ⟨hi, h1, h2⟩
      refine ⟨hi, h1, ?_⟩
      rwa [← List.map_drop, win_good ι P hD T ℓ y hO0 hO1 hO2 hO3 hO4 (x := x) _ _ (hgood1 i hi),
        hfrom i hi, overlay_eq_of_cons ι hx] at h2
    · rintro ⟨hi, h1, h2⟩
      refine ⟨hi, h1, ?_⟩
      rwa [← List.map_drop, win_good ι P hD T ℓ y hO0 hO1 hO2 hO3 hO4 (x := x) _ _ (hgood1 i hi),
        hfrom i hi, overlay_eq_of_cons ι hx]
  have hphi : ∀ i, l[i]? = some μ → ∀ s, (codedGame (leafT D) O).win
      (ℓ, (l.map (mcode ι)).drop (i + 1), (mcode ι μ, s) :: b) ↔ P.phi T ℓ y μ x (fdec s) := by
    intro i hi s
    rw [← List.map_drop, win_good ι P hD T ℓ y hO0 hO1 hO2 hO3 hO4 (x := x) _ _ (hgood2 i hi s),
      hafter i hi, overlay_cons, overlay_eq_of_cons ι hx]
    unfold Setup.phi
    congr!
  unfold ThinValC
  simp only [hcond, hG]
  by_cases hc : μ ∈ P.U T ℓ ∧ ℓ < μ.2 ∧ ¬ P.AW T ℓ y (fromM (P.U T ℓ) μ) x
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((hmem μ).mpr hc.1)
    have hthin : P.thinOffer T ℓ y μ x = (T.offer μ x).filter fun S => ¬ P.phi T ℓ y μ x S := by
      unfold Setup.thinOffer; rw [if_pos hc]
    rw [hthin, gcode_eq_iff_fdec]
    constructor
    · rintro (⟨j, ⟨hj, -⟩, h⟩ | ⟨h, -⟩)
      · obtain rfl := sorted_index_unique hl hi hj
        intro s
        rw [h s, ← mem_gdec', gdec_gcode, hphi i hi, Finset.mem_filter]
      · exact absurd ⟨i, hi, hc.2⟩ h
    · intro h
      refine Or.inl ⟨i, ⟨hi, hc.2⟩, fun s => ?_⟩
      rw [h s, ← mem_gdec', gdec_gcode, hphi i hi, Finset.mem_filter]
  · have hthin : P.thinOffer T ℓ y μ x = T.offer μ x := by
      unfold Setup.thinOffer; rw [if_neg hc]
    rw [hthin]
    constructor
    · rintro (⟨j, ⟨hj, h1, h2⟩, -⟩ | ⟨-, h⟩)
      · exact absurd ⟨(hmem μ).mp (List.mem_of_getElem? hj), h1, h2⟩ hc
      · exact h.symm
    · intro h
      refine Or.inr ⟨fun ⟨j, hj, h1, h2⟩ => hc ⟨(hmem μ).mp (List.mem_of_getElem? hj), h1, h2⟩,
        h.symm⟩

end Val

/-- Sorted lists of codes from `StartC`. -/
theorem sorted_of_startC (P : Setup I) {D : HitData} (hD : D.Agrees P) (T : Tables I) (ℓ : ℕ)
    {O : Oracle} (hO0 : O 0 = rowCode ι T) (hO1 : O 1 = digitCode ι P.R)
    (hO5 : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i') (L : List ℕ) :
    StartC D (ι P.i₀) O ℓ L ↔ ∃ l : List (Move I), L = l.map (mcode ι) ∧ l.Pairwise mlt ∧
      ∀ ν, ν ∈ l ↔ ν ∈ P.U T ℓ := by
  have hleast : ∀ m, LeastC (SlC D (ι P.i₀) O ℓ) (depC O) m ↔ ∃ μ ∈ P.U T ℓ, mcode ι μ = m :=
    leastC_iff ι T (P.Sl ℓ) (slC_iff ι P hD hO1 ℓ) (depC_iff' ι T hO0)
  have hpw : ∀ l : List (Move I), SortedIdx (mltC O) (l.map (mcode ι)) ↔ l.Pairwise mlt := by
    intro l
    rw [sortedIdx_iff, List.pairwise_map]
    simp only [mltC_iff ι hO5]
  constructor
  · rintro ⟨hs, hm⟩
    obtain ⟨l, rfl⟩ := exists_map_mcode ι fun m h' => by
      obtain ⟨μ, -, rfl⟩ := (hleast m).mp ((hm m).mp h')
      exact ⟨μ, rfl⟩
    refine ⟨l, rfl, (hpw l).mp hs, fun μ => ?_⟩
    rw [← List.mem_map_of_injective (mcode_injective ι), hm, hleast]
    constructor
    · rintro ⟨μ', hμ', he⟩; rwa [← mcode_injective ι he]
    · intro h; exact ⟨μ, h, rfl⟩
  · rintro ⟨l, rfl, hl, hmem⟩
    refine ⟨(hpw l).mpr hl, fun m => ?_⟩
    rw [hleast, List.mem_map]
    simp only [hmem]

/-- The row code of the thinning, on codes. -/
def ThinRowC (D : HitData) (i₀ : ℕ) (O : Oracle) (ℓ n : ℕ) : Prop :=
  ∃ m a F, n = Nat.pair (encode (m, a)) F ∧ ValidC O m ∧ ∃ L, StartC D i₀ O ℓ L ∧
    ∀ b : Asg, Functional b → FunctionalV O (b ++ a) → KeysC O L m b → ThinValC D O ℓ L m b F

/-- **The row code of the thinning.** -/
theorem thinRowC_iff (P : Setup I) {D : HitData} (hD : D.Agrees P) (T : Tables I) (ℓ : ℕ)
    (y : ℝ × ℝ) {O : Oracle} (hO0 : O 0 = rowCode ι T) (hO1 : O 1 = digitCode ι P.R)
    (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (hO5 : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ O 5 ↔ i < i')
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (n : ℕ) :
    n ∈ rowCode ι (P.thin T ℓ y) ↔ ThinRowC D (ι P.i₀) O ℓ n := by
  classical
  have hval := thinValC_iff ι P hD T ℓ y hO0 hO1 hO2 hO3 hO4 hO5
  constructor
  · rintro ⟨μ, a, F, rfl, h⟩
    obtain ⟨l, hl, hmem⟩ := exists_sorted (P.U T ℓ)
    refine ⟨mcode ι μ, a, F, rfl, (validC_iff ι hO6 _).mpr ⟨μ, rfl⟩, l.map (mcode ι),
      (sorted_of_startC ι P hD T ℓ hO0 hO1 hO5 _).mpr ⟨l, rfl, hl, hmem⟩,
      fun b hf hfv hk => ?_⟩
    obtain ⟨x, hx⟩ := exists_cons_of_functionalV ι hO6 hfv
    obtain ⟨hxb, hxa⟩ := (cons_append ι).mp hx
    exact (hval l hl hmem μ hf hk hxb F).mpr (h x hxa)
  · rintro ⟨m, a, F, rfl, hv, L, hL, h⟩
    obtain ⟨μ, rfl⟩ := (validC_iff ι hO6 _).mp hv
    obtain ⟨l, rfl, hl, hmem⟩ := (sorted_of_startC ι P hD T ℓ hO0 hO1 hO5 _).mp hL
    refine ⟨μ, a, F, rfl, fun x hx => ?_⟩
    set b := restr ι x (P.before T ℓ μ).toList
    have hk : KeysC O (l.map (mcode ι)) (mcode ι μ) b := by
      intro n
      have hkeys : b.map Prod.fst = (P.before T ℓ μ).toList.map (mcode ι) := by
        simp only [b, restr, List.map_map]
        rfl
      rw [hkeys, List.mem_map]
      simp only [Finset.mem_toList, Setup.before, Finset.mem_union, Finset.mem_filter]
      unfold BelowC
      rw [depC_iff ι T hO0]
      constructor
      · rintro ⟨ν, (hν | ⟨hνU, hlt⟩), rfl⟩
        · exact Or.inl ⟨ν, rfl, hν⟩
        · refine Or.inr ⟨?_, (mltC_iff ι hO5 ν μ).mpr hlt⟩
          exact List.mem_map.mpr ⟨ν, (hmem ν).mpr hνU, rfl⟩
      · rintro (⟨ν, rfl, hν⟩ | ⟨hn, hlt⟩)
        · exact ⟨ν, Or.inl hν, rfl⟩
        · obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hn
          exact ⟨ν, Or.inr ⟨(hmem ν).mp hν, (mltC_iff ι hO5 ν μ).mp hlt⟩, rfl⟩
    have hxb : Cons ι b x := cons_restr ι x _
    exact (hval l hl hmem μ (functional_restr ι x _) hk hxb F).mp
      (h b (functional_restr ι x _) (functionalV_of_cons ι hO6 ((cons_append ι).mpr ⟨hxb, hx⟩)) hk)

end Thin

/-! ## Arithmeticity -/

section Arith

theorem arith_validC : ArithOn fun O (n : ℕ) => ValidC O n :=
  ArithOn.mem 6 (Primrec.fst.comp Primrec.unpair)

theorem arith_functionalV : ArithOn fun O (a : Asg) => FunctionalV O a := by
  have hv : ∀ {β : Type} [Primcodable β] {f : β → ℕ}, Primrec f → ArithOn fun O x => ValidC O (f x) :=
    fun hf => arith_validC.comp hf
  unfold FunctionalV
  arith [hv]

theorem arith_keysC : ArithOn fun O (p : List ℕ × ℕ × Asg) => KeysC O p.1 p.2.1 p.2.2 := by
  have hd : ∀ {β : Type} [Primcodable β] {f g : β → ℕ}, Primrec f → Primrec g →
      ArithOn fun O x => depC O (f x) (g x) := fun hf hg => arith_depC.comp (Primrec.pair hf hg)
  have hl : ∀ {β : Type} [Primcodable β] {f g : β → ℕ}, Primrec f → Primrec g →
      ArithOn fun O x => mltC O (f x) (g x) := fun hf hg => arith_mltC.comp (Primrec.pair hf hg)
  have hm0 : Primrec fun a : Asg => a.map Prod.fst :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd)
  have hm : ∀ {β : Type} [Primcodable β] {a : β → Asg}, Primrec a →
      Primrec fun x => (a x).map Prod.fst := fun ha => hm0.comp ha
  unfold KeysC BelowC
  arith [hd, hl, hm]

variable {D : HitData} (hD : D.Prim)
include hD

theorem arith_win : ArithOn fun O (b : GState) => (codedGame (leafT D) O).win b :=
  (arithGame_codedGame (arith_leafT hD)).win

theorem arith_condC : ArithOn fun O (q : ℕ × List ℕ × ℕ × Asg × ℕ) =>
    CondC D O q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hℓ : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.1 := Primrec.fst
  have hL : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hm : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hi : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h1 : ArithOn fun (_ : Oracle) (q : ℕ × List ℕ × ℕ × Asg × ℕ) => q.2.1[q.2.2.2.2]? = some q.2.2.1 :=
    ArithOn.eq (Primrec.list_getElem?.comp hL hi) (Primrec.option_some.comp hm)
  have h2 : ArithOn fun (_ : Oracle) (q : ℕ × List ℕ × ℕ × Asg × ℕ) => q.1 < (Nat.unpair q.2.2.1).2 :=
    ArithOn.lt hℓ (Primrec.snd.comp (Primrec.unpair.comp hm))
  have h3 : ArithOn fun O (q : ℕ × List ℕ × ℕ × Asg × ℕ) =>
      ¬ (codedGame (leafT D) O).win (q.1, q.2.1.drop q.2.2.2.2, q.2.2.2.1) :=
    ((arith_win hD).comp (Primrec.pair hℓ (Primrec.pair (Primrec.list_drop.comp hi hL) hb))).not
  exact h1.and (h2.and h3)

theorem arith_thinValC : ArithOn fun O (q : ℕ × List ℕ × ℕ × Asg × ℕ) =>
    ThinValC D O q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hℓ : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.1 := Primrec.fst
  have hL : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hm : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hF : Primrec fun q : ℕ × List ℕ × ℕ × Asg × ℕ => q.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  -- the condition at index `i`
  have hc : ArithOn fun O (p : (ℕ × List ℕ × ℕ × Asg × ℕ) × ℕ) =>
      CondC D O p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2 :=
    (arith_condC hD).comp (Primrec.pair (hℓ.comp Primrec.fst) (Primrec.pair (hL.comp Primrec.fst)
      (Primrec.pair (hm.comp Primrec.fst) (Primrec.pair (hb.comp Primrec.fst) Primrec.snd))))
  have hG : ∀ {β : Type} [Primcodable β] {m : β → ℕ} {b : β → Asg} {g : β → ℕ}, Primrec m →
      Primrec b → Primrec g → ArithOn fun O x => olook (O 0) (encode (m x, b x)) = g x :=
    fun hm hb hg => arith_olook' (Primrec.encode.comp (Primrec.pair hm hb)) hg
  -- membership in the coded value of the offer
  have hmemG : ArithOn fun O (p : ((ℕ × List ℕ × ℕ × Asg × ℕ) × ℕ) × ℕ) =>
      p.2 ∈ fdec (olook (O 0) (encode (p.1.1.2.2.1, p.1.1.2.2.2.1))) := by
    have : ArithOn fun O (p : ((ℕ × List ℕ × ℕ × Asg × ℕ) × ℕ) × ℕ) => ∃ g,
        olook (O 0) (encode (p.1.1.2.2.1, p.1.1.2.2.2.1)) = g ∧ p.2 ∈ fdec g := by
      refine ArithOn.ex (ArithOn.and (hG (hm.comp (Primrec.fst.comp (Primrec.fst.comp
        Primrec.fst))) (hb.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd) ?_)
      exact ArithOn.fmem (Primrec.snd.comp Primrec.fst) Primrec.snd
    exact this.of_iff fun _ _ => ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
  have hwin : ArithOn fun O (p : ((ℕ × List ℕ × ℕ × Asg × ℕ) × ℕ) × ℕ) =>
      (codedGame (leafT D) O).win (p.1.1.1, p.1.1.2.1.drop (p.1.2 + 1),
        (p.1.1.2.2.1, p.2) :: p.1.1.2.2.2.1) :=
    (arith_win hD).comp (Primrec.pair (hℓ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.list_drop.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
        (hL.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp (Primrec.pair (hm.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd) (hb.comp (Primrec.fst.comp Primrec.fst)))))
  have hmemF : ArithOn fun (_ : Oracle) (p : ((ℕ × List ℕ × ℕ × Asg × ℕ) × ℕ) × ℕ) =>
      p.2 ∈ fdec p.1.1.2.2.2.2 :=
    ArithOn.fmem Primrec.snd (hF.comp (Primrec.fst.comp Primrec.fst))
  have hleft : ArithOn fun O (q : ℕ × List ℕ × ℕ × Asg × ℕ) => ∃ i,
      CondC D O q.1 q.2.1 q.2.2.1 q.2.2.2.1 i ∧ ∀ s, s ∈ fdec q.2.2.2.2 ↔
        s ∈ fdec (olook (O 0) (encode (q.2.2.1, q.2.2.2.1))) ∧
        ¬ (codedGame (leafT D) O).win (q.1, q.2.1.drop (i + 1), (q.2.2.1, s) :: q.2.2.2.1) :=
    ArithOn.ex (hc.and (ArithOn.all (hmemF.iff (hmemG.and hwin.not))))
  have hright : ArithOn fun O (q : ℕ × List ℕ × ℕ × Asg × ℕ) =>
      (¬ ∃ i, CondC D O q.1 q.2.1 q.2.2.1 q.2.2.2.1 i) ∧
        q.2.2.2.2 = olook (O 0) (encode (q.2.2.1, q.2.2.2.1)) :=
    (ArithOn.ex hc).not.and ((hG hm hb hF).of_iff fun _ _ => eq_comm)
  exact (hleft.or hright).of_iff fun _ _ => Iff.rfl

theorem arith_thinRowC (i₀ : ℕ) : ArithOn fun O (p : ℕ × ℕ) => ThinRowC D i₀ O p.1 p.2 := by
  have hs : ∀ {β : Type} [Primcodable β] {f : β → ℕ} {g : β → List ℕ}, Primrec f → Primrec g →
      ArithOn fun O x => StartC D i₀ O (f x) (g x) :=
    fun hf hg => (arith_startC hD i₀).comp (Primrec.pair hf hg)
  have hv : ∀ {β : Type} [Primcodable β] {f : β → ℕ}, Primrec f → ArithOn fun O x => ValidC O (f x) :=
    fun hf => arith_validC.comp hf
  have hfn : ∀ {β : Type} [Primcodable β] {a : β → Asg}, Primrec a →
      ArithOn fun (_ : Oracle) x => Functional (a x) := fun ha => arith_functional.comp ha
  have hfv : ∀ {β : Type} [Primcodable β] {a : β → Asg}, Primrec a →
      ArithOn fun O x => FunctionalV O (a x) := fun ha => arith_functionalV.comp ha
  have hk : ∀ {β : Type} [Primcodable β] {L : β → List ℕ} {m : β → ℕ} {b : β → Asg}, Primrec L →
      Primrec m → Primrec b → ArithOn fun O x => KeysC O (L x) (m x) (b x) :=
    fun hL hm hb => arith_keysC.comp (Primrec.pair hL (Primrec.pair hm hb))
  have ht : ∀ {β : Type} [Primcodable β] {f₁ : β → ℕ} {f₂ : β → List ℕ} {f₃ : β → ℕ}
      {f₄ : β → Asg} {f₅ : β → ℕ}, Primrec f₁ → Primrec f₂ → Primrec f₃ → Primrec f₄ →
      Primrec f₅ → ArithOn fun O x => ThinValC D O (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x) :=
    fun h1 h2 h3 h4 h5 => (arith_thinValC hD).comp (Primrec.pair h1 (Primrec.pair h2
      (Primrec.pair h3 (Primrec.pair h4 h5))))
  unfold ThinRowC
  arith [hs, hv, hfn, hfv, hk, ht]

end Arith

end E1154.CTM
