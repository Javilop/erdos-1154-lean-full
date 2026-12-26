import Mathlib.SetTheory.ZFC.Rank
import E1154.CTM.TailCanonTree
import E1154.CTM.TailRaw

/-!
# The frozen tail system from raw data (WP3b, for `TailGeneric`; Mathlib only)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4 and §6, proof of Proposition `tail`):
the tail tables are the canonical evaluation of the ground tables of a fusion condition, with the
branches below the stage frozen to their generic values; the reading is the bits tables, with
the exclusion of words of §3.

Here the data are given as numbers, as they will be coded in the stage model:

* `TailRawD`: a set `R` of coordinate codes with the coordinates `pre c` (ordinals), the code
  `c₀` of the least coordinate, activation heights, and the raw oracles of core `TailRaw`
  (`Aent`, `Aval` tree tables, `Bent`, `Bbit` bits tables, `Bfz` the frozen requirements);
* `TailRawD.Ix`: the index type, the codes in `R` ordered as their coordinates (a type in
  `Type`, as `FrozenData` asks), with `ιE` the inclusion into `ℕ`;
* under `TailRawD.Ok`: the tables `T` (core `canonTables` of `rawCanon`), the activation `A`,
  the reading `R` (core `avoidReading` of `bitsReading`), with `i₀_le`, `rate`, `avoidWords`;
* `tailO`: the oracle family of the raw data, with the row code and the digit code as
  arithmetical sets in it (`rowCode_T`, `digitCode_R`), and the index sets (`index_eq`, `range_eq`);
* `legal_of_branches`: a path whose branches lie in the trees read off the tables is legal;
* `stem_of_unique`, `wide_of_normGe`: the hypotheses of `coordTree_canon` from the activation of
  a condition (one node per level up to the height, norms at least `4` from there on).

Search record (26 Dec 2026): core `TailCanon` (`canonTables`, `canonActivation`, `rate_canon`,
`famAt`), `TailRaw` (`rawCanon`, `rawBits`, `rawRowC_iff`, `rawDigitC_iff`), `CanonReading`
(`avoidReading`, `avoidWords_avoidReading`); `TailCanonTree.coordTree_canon`, `TailThin`
(`coordTree`, `rowPath`, `offer_rowPath_congr`), `IterandTree`/`IterandNorm` (`IsTree`,
`NormGe`, `paperNorm`, `le_capNor_iff`); Mathlib `ZFSet.rank`, `ZFSet.IsOrdinal`,
`LinearOrder.lift'`. New: everything below.
-/

universe u

namespace E1154.CTM.Iterand

open Erdos1154 E1154 Erdos1154.Arena

/-! ### Raw data and the index type -/

/-- Raw tail data, as numbers (and the coordinates of the codes). -/
structure TailRawD where
  /-- the codes of the tail coordinates -/
  R : Set ℕ
  /-- the coordinate of a code -/
  pre : ℕ → ZFSet.{u}
  /-- the code of the least tail coordinate -/
  c₀ : ℕ
  /-- the activation height of a code -/
  Lv : ℕ → ℕ
  Aent : Set ℕ
  Aval : Set ℕ
  Bfz : Set ℕ
  Bent : Set ℕ
  Bbit : Set ℕ

namespace TailRawD

variable (D : TailRawD.{u})

/-- The tail index: the codes, ordered as their coordinates. -/
def Ix : Type := {c : ℕ // c ∈ D.R}

/-- The sort key: the rank of the coordinate, then the code. -/
noncomputable def key (c : D.Ix) : Ordinal.{u} ×ₗ ℕ := toLex ((D.pre c.1).rank, c.1)

theorem key_injective : Function.Injective D.key := by
  intro a b h
  have h2 := congrArg (fun z => (ofLex z).2) h
  exact Subtype.ext h2

noncomputable instance : LinearOrder D.Ix := LinearOrder.lift' D.key D.key_injective

theorem lt_def (a b : D.Ix) : a < b ↔ D.key a < D.key b := Iff.rfl

instance : WellFoundedLT D.Ix :=
  (show StrictMono D.key from fun a b h => (D.lt_def a b).mp h).wellFoundedLT

instance : Countable D.Ix := Subtype.countable

/-- The codes, as an embedding into `ℕ`. -/
def ιE : D.Ix ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem ιE_apply (c : D.Ix) : D.ιE c = c.1 := rfl

/-- The conditions on raw data under which they give a frozen tail system. -/
structure Ok : Prop where
  c₀_mem : D.c₀ ∈ D.R
  ord : ∀ c ∈ D.R, (D.pre c).IsOrdinal
  inj : Set.InjOn D.pre D.R
  bot : ∀ c ∈ D.R, D.pre D.c₀ = D.pre c ∨ D.pre D.c₀ ∈ D.pre c
  Lv_inj : Set.InjOn D.Lv D.R
  hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ D.Aent}.Finite
  hB : ∀ j, {n | Nat.pair j n ∈ D.Bent}.Finite

variable {D}

theorem rank_lt_iff {x y : ZFSet.{u}} (hx : x.IsOrdinal) (hy : y.IsOrdinal) :
    x.rank < y.rank ↔ x ∈ y := by
  refine ⟨fun h => ?_, ZFSet.rank_lt_of_mem⟩
  rcases hx.mem_trichotomous hy with h1 | rfl | h1
  · exact h1
  · exact absurd h (lt_irrefl _)
  · exact absurd (ZFSet.rank_lt_of_mem h1) (not_lt.mpr h.le)

/-- Under `Ok`, the order of the index is the order of the coordinates. -/
theorem lt_iff (h : D.Ok) (a b : D.Ix) : a < b ↔ D.pre a.1 ∈ D.pre b.1 := by
  rw [lt_def]
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  have ha := h.ord a.1 a.2
  have hb := h.ord b.1 b.2
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact (rank_lt_iff ha hb).mp h1
    · exfalso
      rcases ha.mem_trichotomous hb with h3 | h3 | h3
      · exact absurd h1 (ne_of_lt (ZFSet.rank_lt_of_mem h3))
      · exact absurd (h.inj a.2 b.2 h3) (ne_of_lt h2)
      · exact absurd h1 (ne_of_gt (ZFSet.rank_lt_of_mem h3))
  · intro h1
    exact Or.inl (ZFSet.rank_lt_of_mem h1)

/-- The least index. -/
def i₀ (h : D.Ok) : D.Ix := ⟨D.c₀, h.c₀_mem⟩

theorem i₀_le (h : D.Ok) (i : D.Ix) : i₀ h ≤ i := by
  rcases h.bot i.1 i.2 with e | e
  · have : i₀ h = i := Subtype.ext (h.inj h.c₀_mem i.2 e)
    exact this.le
  · exact ((lt_iff h (i₀ h) i).mpr e).le

/-- The activation heights on the index. -/
def L (D : TailRawD.{u}) (i : D.Ix) : ℕ := D.Lv i.1

theorem few (h : D.Ok) (k : ℕ) :
    ∃ F : Finset D.Ix, (∀ i, D.L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1 := by
  classical
  have hinj : Set.InjOn D.L {i | D.L i ≤ k} := fun a _ b _ e =>
    Subtype.ext (h.Lv_inj a.2 b.2 e)
  have hfin : {i : D.Ix | D.L i ≤ k}.Finite :=
    Set.Finite.of_finite_image (s := {i : D.Ix | D.L i ≤ k}) (f := D.L)
      ((Set.finite_Iic k).subset fun _ ⟨i, hi, e⟩ => e ▸ hi) hinj
  refine ⟨hfin.toFinset, fun i hi => hfin.mem_toFinset.mpr hi, ?_⟩
  have : hfin.toFinset.card ≤ (Finset.range (k + 1)).card :=
    Finset.card_le_card_of_injOn D.L (fun i hi => by
      simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_range, Set.mem_Iio]; omega) (fun a ha b hb e => hinj (by simpa using ha)
        (by simpa using hb) e)
  simpa using this

/-- The canonical data of the raw tree tables. -/
noncomputable def canon (h : D.Ok) : CanonData D.Ix :=
  rawCanon D.ιE D.L (few h) D.Aent D.Aval D.Bfz h.hA

/-- The tail tables. -/
noncomputable def T (h : D.Ok) : Tables D.Ix := canonTables fcode (canon h)

/-- The activation of the tail tables. -/
noncomputable def A (h : D.Ok) : Activation (T h) := canonActivation fcode (canon h)

/-- The bits data of the raw bits tables. -/
noncomputable def bits (h : D.Ok) : BitData D.Ix := rawBits D.ιE D.Bent D.Bbit D.Bfz h.hB

/-- The reading: the bits, with the exclusion of words from level `k₀` on at `i₀`. -/
noncomputable def Rd (h : D.Ok) (k₀ : ℕ) : Reading D.Ix :=
  avoidReading (bitsReading (bits h)) (i₀ h) k₀

theorem rate (h : D.Ok) : Rate (T h) (A h) := rate_canon fcode (canon h)

theorem avoidWords (h : D.Ok) (k₀ : ℕ) : AvoidWords (T h) (Rd h k₀) (i₀ h) :=
  avoidWords_avoidReading _ _ _ _

/-! ### The oracles of the raw data -/

variable (D) in
/-- The order of the coordinates, on codes. -/
def ordO : Set ℕ := {n | ∃ c ∈ D.R, ∃ c' ∈ D.R, D.pre c ∈ D.pre c' ∧ n = Nat.pair c c'}

variable (D) in
/-- The graph of the activation heights, on codes. -/
def lvO : Set ℕ := {n | ∃ c ∈ D.R, n = Nat.pair c (D.Lv c)}

variable (D) in
/-- The oracle family of the raw data: `5` order, `6` codes, `9` heights, `11`-`15` raw tables
(the layout of core `TailRaw`). -/
def tailO : E1154.CTM.Oracle := fun i =>
  if i = 5 then ordO D else if i = 6 then D.R else if i = 9 then lvO D else
  if i = 11 then D.Aent else if i = 12 then D.Aval else if i = 13 then D.Bfz else
  if i = 14 then D.Bent else if i = 15 then D.Bbit else ∅

theorem tailO5 (h : D.Ok) (η ξ : D.Ix) :
    Nat.pair (D.ιE η) (D.ιE ξ) ∈ tailO D 5 ↔ η < ξ := by
  simp only [tailO, if_pos rfl, ιE_apply, ordO, Set.mem_setOf_eq, lt_iff h]
  constructor
  · rintro ⟨c, hc, c', hc', hm, e⟩
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp e
    exact hm
  · intro hm
    exact ⟨η.1, η.2, ξ.1, ξ.2, hm, rfl⟩

theorem tailO6 (m : ℕ) : m ∈ tailO D 6 ↔ ∃ ξ : D.Ix, D.ιE ξ = m := by
  simp only [tailO, show (6 : ℕ) ≠ 5 by decide, if_false, if_pos rfl, ιE_apply]
  exact ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨ξ, e⟩ => e ▸ ξ.2⟩

theorem tailO9 (ξ : D.Ix) (l : ℕ) : Nat.pair (D.ιE ξ) l ∈ tailO D 9 ↔ D.L ξ = l := by
  simp only [tailO, show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide, if_false,
    if_pos rfl, ιE_apply, lvO, Set.mem_setOf_eq, L]
  constructor
  · rintro ⟨c, -, e⟩
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp e
    rfl
  · rintro rfl
    exact ⟨ξ.1, ξ.2, rfl⟩

theorem tailO11 : tailO D 11 = D.Aent := by simp [tailO]
theorem tailO12 : tailO D 12 = D.Aval := by simp [tailO]
theorem tailO13 : tailO D 13 = D.Bfz := by simp [tailO]
theorem tailO14 : tailO D 14 = D.Bent := by simp [tailO]
theorem tailO15 : tailO D 15 = D.Bbit := by simp [tailO]

/-- **The row code of the tail tables**, arithmetical in the raw oracles. -/
theorem rowCode_T (h : D.Ok) : rowCode D.ιE (T h) = {n | RawRowC (tailO D) n} := by
  ext n
  exact (rawRowC_iff D.ιE D.L (few h) h.hA (tailO5 h) tailO6 tailO9 tailO11 tailO12 tailO13
    n).symm

/-- **The digit code of the reading**, arithmetical in the raw oracles. -/
theorem digitCode_Rd (h : D.Ok) (k₀ : ℕ) :
    digitCode D.ιE (Rd h k₀) = {n | RawDigitC D.c₀ k₀ (tailO D) n} := by
  ext n
  exact (rawDigitC_iff D.ιE h.hB tailO6 tailO13 tailO14 tailO15 (i₀ h) k₀ n).symm

/-- The index set of the coding, as raw data. -/
theorem index_eq (h : D.Ok) :
    {n | ∃ i i' : D.Ix, n = Nat.pair (D.ιE i) (D.ιE i') ∧ i < i'} = ordO D := by
  ext n
  simp only [Set.mem_setOf_eq, ordO, ιE_apply, lt_iff h]
  constructor
  · rintro ⟨i, i', rfl, hm⟩
    exact ⟨i.1, i.2, i'.1, i'.2, hm, rfl⟩
  · rintro ⟨c, hc, c', hc', hm, rfl⟩
    exact ⟨⟨c, hc⟩, ⟨c', hc'⟩, rfl, hm⟩

theorem range_eq : {m | ∃ i : D.Ix, D.ιE i = m} = D.R := by
  ext m
  exact ⟨fun ⟨i, e⟩ => e ▸ i.2, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩

end TailRawD

/-! ### Legal paths from branches in the trees -/

section Legal

variable {J : Type} [LinearOrder J]

/-- A path whose branch at `ξ` lies in the tree of the tables at `ξ` along it makes legal moves
at `ξ`. -/
theorem legal_at_of_branch (enc : Finset ℕ → ℕ) (henc : Function.Injective enc) (T : Tables J)
    (y : Path J) (ξ : J) (k : ℕ) (hb : branchNode enc y ξ (k + 1) ∈ coordTree enc T ξ y) :
    y (ξ, k) ∈ T.offer (ξ, k) y := by
  obtain ⟨s, hs, hoff⟩ := hb
  have hlen : s.length = k + 1 := by
    have := congrArg List.length hs
    simp [length_branchNode] at this
    omega
  have hsk : s = (List.range (k + 1)).map fun l => y (ξ, l) := by
    apply List.map_injective_iff.mpr henc
    rw [← hs]
    unfold branchNode
    simp [List.map_map]
  have hk : k < s.length := by omega
  have h1 := hoff k hk
  have e1 : s[k] = y (ξ, k) := by
    simp only [hsk, List.getElem_map, List.getElem_range]
  rw [e1] at h1
  have e2 : T.offer (ξ, k) (rowPath y ξ s) = T.offer (ξ, k) y := by
    refine (T.based (ξ, k)).eq fun ν hν => ?_
    rcases mlt_iff'.mp hν with h3 | ⟨h3, h4⟩
    · simp [rowPath, ne_of_lt h3]
    · simp only [rowPath, h3, if_true]
      have hν2 : ν.2 < s.length := by omega
      rw [List.getD_eq_getElem _ _ hν2]
      simp only [hsk, List.getElem_map, List.getElem_range]
      exact congrArg y (Prod.ext h3.symm rfl)
  rwa [e2] at h1

/-- **Legality from the branches.** If the tree of the tables at every coordinate, along `y`, is
a set containing the branches of `y`, then `y` is legal. -/
theorem legal_of_branches (enc : Finset ℕ → ℕ) (henc : Function.Injective enc) (T : Tables J)
    (y : Path J) (hb : ∀ ξ k, branchNode enc y ξ (k + 1) ∈ coordTree enc T ξ y) : T.Legal y :=
  fun μ => legal_at_of_branch enc henc T y μ.1 μ.2 (hb μ.1 μ.2)

end Legal

/-! ### Activation: one node per level, then wide families -/

section Activation

open CappedNorm

variable {T : Set (List ℕ)}

/-- Below the activation height a node has exactly one successor option. -/
theorem stem_of_unique (hT : (paperNorm fcode fcode_injective).IsTree T) {L : ℕ}
    (huniq : ∀ s ∈ T, ∀ t ∈ T, s.length ≤ L → t.length ≤ L → s.length = t.length → s = t)
    {s : List ℕ} (hs : s ∈ T) (hl : s.length < L) : (famAt fcode s T s.length).card = 1 := by
  classical
  obtain ⟨o, ho⟩ := hT.succ s hs
  have hfull := hT.full ho
  have hlast : (s ++ [o])[s.length]'(by simp) ∈ (paperNorm fcode fcode_injective).opts s.length :=
    hfull s.length (by simp)
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hlast
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hlast
  refine Finset.card_eq_one.mpr ⟨S, ?_⟩
  ext S'
  simp only [Finset.mem_singleton, mem_famAt]
  constructor
  · rintro ⟨-, hS'⟩
    have e := huniq _ hS' _ ho (by simp; omega) (by simp; omega) (by simp)
    exact fcode_injective (List.append_cancel_left e |> fun h => List.singleton_inj.mp h)
  · rintro rfl
    exact ⟨hS, ho⟩

/-- From the activation height on, norms at least `4` give width at least `2^(B_k/2)`. -/
theorem wide_of_normGe (hT : (paperNorm fcode fcode_injective).IsTree T) {L : ℕ}
    (hnorm : (paperNorm fcode fcode_injective).NormGe T 4 L)
    {s : List ℕ} (hs : s ∈ T) (hl : L ≤ s.length) :
    2 ^ (Bk s.length / 2) ≤ wd s.length (famAt fcode s T s.length) := by
  classical
  have h4 := hnorm s hs hl
  rw [paperNorm_norAt] at h4
  obtain ⟨-, hcap⟩ := le_capNor_iff.mp h4
  unfold CapP at hcap
  -- the family behind the norm is the family of successors
  have hfam : optsIn fcode s.length ((paperNorm fcode fcode_injective).succF T s) =
      famAt fcode s T s.length := by
    ext S
    simp only [optsIn, Finset.mem_filter, mem_famAt, CappedNorm.succF, paperNorm,
      Finset.mem_image]
    constructor
    · rintro ⟨hS, -, h2⟩
      exact ⟨hS, h2⟩
    · rintro ⟨hS, h2⟩
      exact ⟨hS, ⟨S, hS, rfl⟩, h2⟩
  have hw : wdOf fcode s.length ((paperNorm fcode fcode_injective).succF T s) =
      wd s.length (famAt fcode s T s.length) := by
    unfold wdOf; rw [hfam]
  rw [hw] at hcap
  set w := wd s.length (famAt fcode s T s.length)
  set B := Bk s.length
  -- `2^(3B) ≤ w^4` gives `2^(B/2) ≤ w`
  by_contra hlt
  push_neg at hlt
  have h1 : w ^ 4 < (2 ^ (B / 2)) ^ 4 := Nat.pow_lt_pow_left hlt (by norm_num)
  have h2 : (2 ^ (B / 2)) ^ 4 ≤ 2 ^ (3 * B) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ ((4 - 1) * B) ≤ w ^ 4 := hcap
  norm_num at h3
  omega

end Activation

end E1154.CTM.Iterand
