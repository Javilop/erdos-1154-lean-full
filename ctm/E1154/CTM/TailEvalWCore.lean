import E1154.CTM.TailSysComb

/-!
# The canonical evaluation of tables, combinatorial part (WP3b, for `TailGeneric`; Mathlib only)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4): along the generic history, the tail
tables built from the ground tables give the trees of the condition, and the bits tables give
the named real. This file is the part of the argument that does not see the forcing: the raw
data of `TailSysComb` (`TailRawD`) evaluated through an abstract table, whose entries `f ∈ E`
have requirement sets `req f` (finite sets of codes `⟪c, encode s⟫`), values, and a notion
`OnB f` of lying on the branches.

* `exists_fdec_eq`, `finite_codes`, `finite_pairSet`: requirement codes;
* `rawSat_iff_forall`, `rawSatAll_iff_forall`: core's `RawSat`/`RawSatAll` of a code listing
  `⟪c a, g a⟫`, one requirement at a time;
* `TailRawD.req_lt_iff`, `TailRawD.req_iff`: one requirement, tail or frozen;
* `branch_iff_of_exists`: a path whose branch passes through the nodes of a branch that has a
  node of each height passes exactly through them;
* `unionVal_rawCanon_of_table`: the union of the values of the satisfied raw entries is the tree
  that the table reads;
* `coordTree_T_of`: the tree of the tail tables at a coordinate is a tree that the tables read,
  if it has one node per level up to the activation height and norms at least `4` from there;
* `digit_rawBits_of_table`: a digit of the raw bits reading is the bit that the table reads;
* `eq_or_mem_of_subset`, `mem_of_not_subset`: ordinals.

Search record (26 Dec 2026): core `TailRaw` (`RawSat`, `RawSatAll`, `mem_unionVal_rawCanon`,
`rawBits_digit_true_iff`, `fullNodes`, `rawNode_encode`), `FinCode` (`fdec_fcode`,
`fdec_injective`), `TailSysComb` (`TailRawD`, `lt_iff`, `stem_of_unique`, `wide_of_normGe`),
`TailCanonTree.coordTree_canon`, `IterandNorm.mem_paperOpts_iff`; Mathlib
`ZFSet.IsOrdinal.mem_trichotomous`. New: everything below.
-/

universe u

namespace E1154.CTM.Iterand

open Erdos1154 E1154

/-! ### Requirement codes -/

/-- Some code has a given finite set of requirements. -/
theorem exists_fdec_eq {S : Set ℕ} (hS : S.Finite) : ∃ n, (↑(fdec n) : Set ℕ) = S :=
  ⟨fcode hS.toFinset, by rw [fdec_fcode, Set.Finite.coe_toFinset]⟩

/-- The codes of finitely many requirement sets are finitely many. -/
theorem finite_codes {α : Type*} {S : Set α} (hS : S.Finite) (req : α → Set ℕ) :
    {n | ∃ f ∈ S, (↑(fdec n) : Set ℕ) = req f}.Finite := by
  refine (hS.biUnion (t := fun f => {n | (↑(fdec n) : Set ℕ) = req f}) fun f _ => ?_).subset ?_
  · exact Set.Subsingleton.finite fun a ha b hb =>
      fdec_injective (Finset.coe_injective (ha.trans hb.symm))
  · rintro n ⟨f, hf, hn⟩
    exact Set.mem_biUnion hf hn

/-- Finitely many requirements `⟪c a, g a⟫`. -/
theorem finite_pairSet {α : Type*} {PF : α → Prop} (hS : {a | PF a}.Finite) (c g : α → ℕ) :
    {m | ∃ a, PF a ∧ m = Nat.pair (c a) (g a)}.Finite :=
  (hS.image fun a => Nat.pair (c a) (g a)).subset fun _ ⟨a, ha, hm⟩ => ⟨a, ha, hm.symm⟩

theorem mem_fdec_iff_of {n : ℕ} {S : Set ℕ} (hn : (↑(fdec n) : Set ℕ) = S) (m : ℕ) :
    m ∈ fdec n ↔ m ∈ S :=
  Finset.mem_coe.symm.trans (Set.ext_iff.mp hn m)

/-- `fullNodes` is the full tree of the paper's norm on binary codes. -/
theorem mem_fullNodes_iff (t : List ℕ) :
    t ∈ fullNodes ↔ t ∈ (paperNorm fcode fcode_injective).Full := by
  unfold fullNodes CappedNorm.Full
  exact forall_congr' fun k => forall_congr' fun hk =>
    (mem_paperOpts_iff fcode fcode_injective fdec fdec_fcode fcode_fdec).symm

/-! ### Requirements one at a time -/

section Req

variable {J : Type} {α : Type*}

/-- `RawSat` of a code listing the requirements `⟪c a, g a⟫` for `PF a`. -/
theorem rawSat_iff_forall [LinearOrder J] {ι : J ↪ ℕ} {Bfz : Set ℕ} {ξ : J} {y : Path J}
    {n : ℕ} (PF : α → Prop) (c g : α → ℕ)
    (hn : (↑(fdec n) : Set ℕ) = {m | ∃ a, PF a ∧ m = Nat.pair (c a) (g a)}) (Q : α → Prop)
    (hQ : ∀ a, PF a → (((c a ∈ Set.range ι → ∃ η, ι η = c a ∧ η < ξ ∧
        branchNode fcode y η (rawNode (g a)).length = rawNode (g a)) ∧
      (c a ∉ Set.range ι → Nat.pair (c a) (g a) ∈ Bfz)) ↔ Q a)) :
    RawSat ι Bfz ξ y n ↔ ∀ a, PF a → Q a := by
  unfold RawSat
  constructor
  · intro h a ha
    refine (hQ a ha).mp ?_
    have h1 := h _ ((mem_fdec_iff_of hn _).mpr ⟨a, ha, rfl⟩)
    simpa only [Nat.unpair_pair] using h1
  · intro h m hm
    obtain ⟨a, ha, rfl⟩ := (mem_fdec_iff_of hn m).mp hm
    simpa only [Nat.unpair_pair] using (hQ a ha).mpr (h a ha)

/-- `RawSatAll` of a code listing the requirements `⟪c a, g a⟫` for `PF a`. -/
theorem rawSatAll_iff_forall {ι : J ↪ ℕ} {Bfz : Set ℕ} {y : Path J} {n : ℕ} (PF : α → Prop)
    (c g : α → ℕ) (hn : (↑(fdec n) : Set ℕ) = {m | ∃ a, PF a ∧ m = Nat.pair (c a) (g a)})
    (Q : α → Prop)
    (hQ : ∀ a, PF a → (((c a ∈ Set.range ι → ∃ η, ι η = c a ∧
        branchNode fcode y η (rawNode (g a)).length = rawNode (g a)) ∧
      (c a ∉ Set.range ι → Nat.pair (c a) (g a) ∈ Bfz)) ↔ Q a)) :
    RawSatAll ι Bfz y n ↔ ∀ a, PF a → Q a := by
  unfold RawSatAll
  constructor
  · intro h a ha
    refine (hQ a ha).mp ?_
    have h1 := h _ ((mem_fdec_iff_of hn _).mpr ⟨a, ha, rfl⟩)
    simpa only [Nat.unpair_pair] using h1
  · intro h m hm
    obtain ⟨a, ha, rfl⟩ := (mem_fdec_iff_of hn m).mp hm
    simpa only [Nat.unpair_pair] using (hQ a ha).mpr (h a ha)

/-- If some node of each height is passed through, and `y` follows every node passed through,
then `y` follows exactly the nodes passed through. -/
theorem branch_iff_of_exists {y : Path J} {η : J} (Thr : List ℕ → Prop)
    (hex : ∀ ℓ, ∃ s, s.length = ℓ ∧ Thr s)
    (hy : ∀ s, Thr s → branchNode fcode y η s.length = s) (s : List ℕ) :
    branchNode fcode y η s.length = s ↔ Thr s := by
  refine ⟨fun h => ?_, hy s⟩
  obtain ⟨s', hl, hs'⟩ := hex s.length
  have h1 := hy s' hs'
  rw [hl, h] at h1
  rw [h1]
  exact hs'

end Req

namespace TailRawD

variable {D : TailRawD.{u}}

theorem mem_range_ιE {c : ℕ} : c ∈ Set.range D.ιE ↔ c ∈ D.R :=
  ⟨fun ⟨i, h⟩ => h ▸ i.2, fun hc => ⟨⟨c, hc⟩, rfl⟩⟩

/-- One requirement of an entry read at `ξ₀`: a tail coordinate below `ξ₀` by the branch of `y`,
a frozen one by `Bfz`. -/
theorem req_lt_iff (hok : D.Ok) {ξ₀ : D.Ix} {y : Path D.Ix} {Bfz : Set ℕ} {c : ℕ}
    {s : List ℕ} {Thr : Prop}
    (htail : ∀ hc : c ∈ D.R, D.pre c ∈ D.pre ξ₀.1 ∧
      (branchNode fcode y ⟨c, hc⟩ s.length = s ↔ Thr))
    (hfz : c ∉ D.R → (Nat.pair c (Encodable.encode s) ∈ Bfz ↔ Thr)) :
    ((c ∈ Set.range D.ιE → ∃ η, D.ιE η = c ∧ η < ξ₀ ∧
        branchNode fcode y η (rawNode (Encodable.encode s)).length =
          rawNode (Encodable.encode s)) ∧
      (c ∉ Set.range D.ιE → Nat.pair c (Encodable.encode s) ∈ Bfz)) ↔ Thr := by
  rw [rawNode_encode, mem_range_ιE]
  by_cases hc : c ∈ D.R
  · obtain ⟨hlt, hb⟩ := htail hc
    constructor
    · rintro ⟨h1, -⟩
      obtain ⟨η, hη, -, hbη⟩ := h1 hc
      obtain rfl : η = ⟨c, hc⟩ := Subtype.ext hη
      exact hb.mp hbη
    · intro hT
      exact ⟨fun _ => ⟨⟨c, hc⟩, rfl, (lt_iff hok _ _).mpr hlt, hb.mpr hT⟩, fun h => absurd hc h⟩
  · constructor
    · rintro ⟨-, h2⟩
      exact (hfz hc).mp (h2 hc)
    · intro hT
      exact ⟨fun h => absurd h hc, fun _ => (hfz hc).mpr hT⟩

/-- One requirement of a bit entry: a tail coordinate by the branch of `y`, a frozen one by
`Bfz`. -/
theorem req_iff {y : Path D.Ix} {Bfz : Set ℕ} {c : ℕ} {s : List ℕ} {Thr : Prop}
    (htail : ∀ hc : c ∈ D.R, branchNode fcode y ⟨c, hc⟩ s.length = s ↔ Thr)
    (hfz : c ∉ D.R → (Nat.pair c (Encodable.encode s) ∈ Bfz ↔ Thr)) :
    ((c ∈ Set.range D.ιE → ∃ η, D.ιE η = c ∧
        branchNode fcode y η (rawNode (Encodable.encode s)).length =
          rawNode (Encodable.encode s)) ∧
      (c ∉ Set.range D.ιE → Nat.pair c (Encodable.encode s) ∈ Bfz)) ↔ Thr := by
  rw [rawNode_encode, mem_range_ιE]
  by_cases hc : c ∈ D.R
  · constructor
    · rintro ⟨h1, -⟩
      obtain ⟨η, hη, hbη⟩ := h1 hc
      obtain rfl : η = ⟨c, hc⟩ := Subtype.ext hη
      exact (htail hc).mp hbη
    · intro hT
      exact ⟨fun _ => ⟨⟨c, hc⟩, rfl, (htail hc).mpr hT⟩, fun h => absurd hc h⟩
  · constructor
    · rintro ⟨-, h2⟩
      exact (hfz hc).mp (h2 hc)
    · intro hT
      exact ⟨fun h => absurd h hc, fun _ => (hfz hc).mpr hT⟩

end TailRawD

/-! ### Trees -/

/-- **The values of the satisfied raw entries** at `(ξ₀, k + 1)` are the nodes of height
`≤ k + 1` of the tree `U` that a table reads: some entry of the table lies on the branches, and
every entry on the branches has the right full nodes of height `≤ k + 1`. -/
theorem unionVal_rawCanon_of_table (D : TailRawD.{u}) (hok : D.Ok) (ξ₀ : D.Ix) (y : Path D.Ix)
    (k : ℕ) {α : Type*} (E : Set α) (req : α → Set ℕ) (V : α → List ℕ → Prop) (OnB : α → Prop)
    (U : Set (List ℕ))
    (hAent : ∀ n, (∃ f ∈ E, (↑(fdec n) : Set ℕ) = req f) →
      Nat.pair (Nat.pair (D.ιE ξ₀) (k + 1)) n ∈ D.Aent)
    (hAval : ∀ n (t : List ℕ),
      Nat.pair (Nat.pair (Nat.pair (D.ιE ξ₀) (k + 1)) n) (Encodable.encode t) ∈ D.Aval ↔
        ∃ f ∈ E, (↑(fdec n) : Set ℕ) = req f ∧ V f t)
    (hsat : ∀ f ∈ E, ∀ n, (↑(fdec n) : Set ℕ) = req f → (RawSat D.ιE D.Bfz ξ₀ y n ↔ OnB f))
    (hfin : ∀ f ∈ E, (req f).Finite) (hex : ∃ f ∈ E, OnB f)
    (hcor : ∀ f ∈ E, OnB f → ∀ t : List ℕ, t.length ≤ k + 1 → t ∈ fullNodes → (V f t ↔ t ∈ U))
    (hfull : ∀ t ∈ U, t ∈ fullNodes) (t : List ℕ) (ht : t.length ≤ k + 1) :
    t ∈ unionVal (Sat fcode (TailRawD.canon hok).ι ξ₀ y) ((TailRawD.canon hok).ent ξ₀ (k + 1)) ↔
      t ∈ U := by
  refine (mem_unionVal_rawCanon D.ιE D.L (TailRawD.few hok) D.Aent D.Aval D.Bfz hok.hA y ξ₀ k
    ht).trans ?_
  constructor
  · rintro ⟨n, -, hs, hv, htf⟩
    obtain ⟨f, hf, hn, hV⟩ := (hAval n t).mp hv
    exact (hcor f hf ((hsat f hf n hn).mp hs) t ht htf).mp hV
  · intro htU
    obtain ⟨f, hf, hOn⟩ := hex
    obtain ⟨n, hn⟩ := exists_fdec_eq (hfin f hf)
    have hV := (hcor f hf hOn t ht (hfull t htU)).mpr htU
    exact ⟨n, hAent n ⟨f, hf, hn⟩, (hsat f hf n hn).mpr hOn, (hAval n t).mpr ⟨f, hf, hn, hV⟩,
      hfull t htU⟩

/-- **The tree of the tail tables** at `ξ₀` along `y` is a tree `U` of the paper's norm that the
raw entries read (`hval`), with one node at each level up to the activation height and norms at
least `4` from there on. -/
theorem coordTree_T_of (D : TailRawD.{u}) (hok : D.Ok) (ξ₀ : D.Ix) (y : Path D.Ix)
    (U : Set (List ℕ)) (hU : (paperNorm fcode fcode_injective).IsTree U)
    (huniq : ∀ s ∈ U, ∀ t ∈ U, s.length ≤ D.Lv (D.ιE ξ₀) → t.length ≤ D.Lv (D.ιE ξ₀) →
      s.length = t.length → s = t)
    (hnorm : (paperNorm fcode fcode_injective).NormGe U 4 (D.Lv (D.ιE ξ₀)))
    (hval : ∀ k (t : List ℕ), t.length ≤ k + 1 →
      (t ∈ unionVal (Sat fcode (TailRawD.canon hok).ι ξ₀ y)
        ((TailRawD.canon hok).ent ξ₀ (k + 1)) ↔ t ∈ U)) :
    coordTree fcode (TailRawD.T hok) ξ₀ y = U := by
  refine coordTree_canon (TailRawD.canon hok) ξ₀ y U hU.nil_mem (fun t ht s hs => hU.prefix_mem ht hs) ?_ hval
    (fun s hs hl => stem_of_unique hU huniq hs hl) (fun s hs hl => wide_of_normGe hU hnorm hs hl)
  intro t ht
  refine ⟨t.map fdec, ?_, fun k hk => ?_⟩
  · rw [List.map_map]
    conv_lhs => rw [← List.map_id t]
    exact List.map_congr_left fun a _ => (fcode_fdec a).symm
  · have hk' : k < t.length := by simpa using hk
    have h1 := (mem_fullNodes_iff t).mpr (hU.full ht) k hk'
    simpa using h1

/-- The nodes of a tree of the paper's norm are full nodes. -/
theorem fullNodes_of_isTree {U : Set (List ℕ)} (hU : (paperNorm fcode fcode_injective).IsTree U)
    (t : List ℕ) (ht : t ∈ U) : t ∈ fullNodes :=
  (mem_fullNodes_iff t).mpr (hU.full ht)

/-! ### Bits -/

/-- **A digit of the raw bits reading** is the bit read by a table: some entry lies on the
branches, and every entry on the branches has the right bit. -/
theorem digit_rawBits_of_table {J : Type} (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ)
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) (j : ℕ) (y : Path J) {α : Type*} (E : Set α)
    (req : α → Set ℕ) (bit1 : α → Prop) (OnB : α → Prop) (X : Prop)
    (hBent : ∀ n, (∃ f ∈ E, (↑(fdec n) : Set ℕ) = req f) → Nat.pair j n ∈ Bent)
    (hBbit : ∀ n, Nat.pair (Nat.pair j n) (Nat.pair j 1) ∈ Bbit ↔
      ∃ f ∈ E, (↑(fdec n) : Set ℕ) = req f ∧ bit1 f)
    (hsat : ∀ f ∈ E, ∀ n, (↑(fdec n) : Set ℕ) = req f → (RawSatAll ι Bfz y n ↔ OnB f))
    (hfin : ∀ f ∈ E, (req f).Finite) (hex : ∃ f ∈ E, OnB f)
    (hcor : ∀ f ∈ E, OnB f → (bit1 f ↔ X)) :
    (bitsReading (rawBits ι Bent Bbit Bfz hB)).digit j y = true ↔ X := by
  rw [rawBits_digit_true_iff]
  constructor
  · rintro ⟨n, -, hs, hb⟩
    obtain ⟨f, hf, hn, hbit⟩ := (hBbit n).mp hb
    exact (hcor f hf ((hsat f hf n hn).mp hs)).mp hbit
  · intro hX
    obtain ⟨f, hf, hOn⟩ := hex
    obtain ⟨n, hn⟩ := exists_fdec_eq (hfin f hf)
    exact ⟨n, hBent n ⟨f, hf, hn⟩, (hsat f hf n hn).mpr hOn,
      (hBbit n).mpr ⟨f, hf, hn, (hcor f hf hOn).mpr hX⟩⟩

/-! ### Ordinals -/

theorem eq_or_mem_of_subset {θ ξ : ZFSet.{u}} (hθ : θ.IsOrdinal) (hξ : ξ.IsOrdinal)
    (h : θ ⊆ ξ) : θ = ξ ∨ θ ∈ ξ := by
  rcases hθ.mem_trichotomous hξ with h1 | h1 | h1
  · exact Or.inr h1
  · exact Or.inl h1
  · exact absurd (h h1) (ZFSet.mem_irrefl ξ)

theorem mem_of_not_subset {θ η : ZFSet.{u}} (hθ : θ.IsOrdinal) (hη : η.IsOrdinal)
    (h : ¬ θ ⊆ η) : η ∈ θ := by
  rcases hη.mem_trichotomous hθ with h1 | rfl | h1
  · exact h1
  · exact absurd (fun _ hx => hx) h
  · exact absurd (hη.isTransitive _ h1) h

end E1154.CTM.Iterand
