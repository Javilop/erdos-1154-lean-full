import Mathlib
import E1154.CTM.CodedCanon
import E1154.CTM.CanonReading

/-!
# Tail tables from raw oracles (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3, Proposition `tail`): the tail table system
is built from finite ground tables that the forcing argument provides as sets; in a model they
are given by a few sets of naturals (the raw oracles, reals of the model). This file reads the
data of `TailCanon.CanonData` and `CanonReading.BitData` off such raw oracles, for a tail index
`ι : J ↪ ℕ`:

* `Aent`: `⟪⟪c, h⟫, n⟫ ∈ Aent` when the tree table at the coordinate code `c`, height `h`, has an
  entry with requirement code `n`; `fdec n` is the finite set of the `⟪c', v⟫` (the branch at the
  coordinate code `c'` passes through the node with code `v`);
* `Aval`: `⟪⟪⟪c, h⟫, n⟫, v⟫ ∈ Aval` when the value of that entry contains the node coded `v`;
* `Bent`: `⟪j, n⟫ ∈ Bent` when the bits table of the first `j + 1` bits has an entry with
  requirement code `n`; `Bbit`: `⟪⟪j, n⟫, ⟪k, 1⟫⟫ ∈ Bbit` when that entry gives bit `k` the value
  `1` (`true`; other members of `Bbit` are ignored);
* `Bfz`: `⟪c', v⟫ ∈ Bfz` for the frozen information (a non-tail coordinate passing through a
  node).

Node codes are `Encodable.encode`, decoded by `rawNode = Denumerable.ofNat (List ℕ)`. A
requirement whose coordinate code is in the range of `ι` is a tail requirement and is kept (as
the list entry `rawReq m`); the others are frozen: they are checked against `Bfz` and dropped.

* `rawEnt`, `rawCanon`: the entries (requirement and value lists without repetition, values
  restricted to the nodes of height `≤ h` made of option codes, `fullNodes`, so that they are
  finite: `rawEnt_finite`); `mem_unionVal_rawCanon` is the semantic link: the union of the values
  of the satisfied entries is read directly from the raw oracles (`RawSat`).
* `rawBent`, `rawBits`: the bit entries; `rawBits_digit_true_iff`, `rawBits_digit_of`.
* Codes, with oracles `6` the range of `ι`, `11` `Aent`, `12` `Aval`, `13` `Bfz`, `14` `Bent`,
  `15` `Bbit`: the layouts of oracle `8` of `CodedCanon` and oracle `10` of `CanonReading` are
  arithmetical (`RawEntC`, `arith_rawEntC`, `rawEntC_iff`; `RawBitC`, `arith_rawBitC`,
  `rawBitC_iff`). Substituting them for those slots (`ArithOn.subst`) gives the row code of the
  canonical tables (`RawRowC`, `arith_rawRowC`, `rawRowC_iff`, oracles `5, 6, 9, 11, 12, 13`)
  and the digit code of the avoiding reading (`RawDigitC`, `arith_rawDigitC`, `rawDigitC_iff`,
  oracles `6, 13, 14, 15`) as arithmetical in the raw oracles.

Search record (26 Dec 2026): WP3b's `TailCanon` (`TEntry`, `CanonData`, `branchNode`, `Sat`,
`unionVal`, `canonTables`), `CodedCanon` (`CanonEvC`, `canonOptC_iff`, `arith_canonOptC`,
`rowCode_canon_iff`, `arith_rowCode_canon`), `CanonReading` (`BitData`, `SatAll`,
`bitsReading`, `bitsReading_digit`, `avoidReading`, `AvoidEvD`, `digitCode_avoid_iff`,
`arith_digitCode_avoid`), `RowCodeGen` (`RowC`, `DigitC`); WP5's `FinCode` (`fdec`, `fcode`,
`ArithOn.fmem`), `Arith` (`ArithOn`, `ArithOn.subst`; the parametric `ArithSubst.substP` is not
needed, the substituted sets do not depend on the argument). Mathlib: `Denumerable.ofNat_encode`,
`List.finite_length_le`, `List.finite_length_eq`, `List.perm_ext_iff_of_nodup`,
`List.nodup_iff_getElem?_ne_getElem?`. No existing file reads the tables off raw oracles; new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## Raw requirements and values -/

section Raw

variable {J : Type}

/-- The node with code `v` (node codes are `Encodable.encode`). -/
def rawNode (v : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) v

theorem rawNode_encode (s : List ℕ) : rawNode (encode s) = s := Denumerable.ofNat_encode s

theorem encode_rawNode (v : ℕ) : encode (rawNode v) = v := Denumerable.encode_ofNat v

/-- The requirement coded `m`: the coordinate code `(unpair m).1` and the node coded
`(unpair m).2`. -/
def rawReq (m : ℕ) : ℕ × List ℕ := ((Nat.unpair m).1, rawNode (Nat.unpair m).2)

theorem eq_rawReq_iff (r : ℕ × List ℕ) (m : ℕ) :
    r = rawReq m ↔ r.1 = (Nat.unpair m).1 ∧ encode r.2 = (Nat.unpair m).2 := by
  obtain ⟨a, s⟩ := r
  unfold rawReq
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨fun h => by rw [h, encode_rawNode], fun h => ?_⟩
  rw [← h, rawNode_encode]

/-- Lists of option codes whose `k`-th entry codes an option of level `k`. -/
def fullNodes : Set (List ℕ) := {t | ∀ k (hk : k < t.length), fdec t[k] ∈ allOpts k}

/-- The frozen requirements of the requirement code `n` hold. -/
def RawFrozen (ι : J ↪ ℕ) (Bfz : Set ℕ) (n : ℕ) : Prop :=
  ∀ m ∈ fdec n, (Nat.unpair m).1 ∉ Set.range ι → m ∈ Bfz

/-- `req` lists, without repetition, the tail requirements of the requirement code `n`. -/
def RawReqList (ι : J ↪ ℕ) (n : ℕ) (req : List (ℕ × List ℕ)) : Prop :=
  req.Nodup ∧ ∀ r, r ∈ req ↔ ∃ m ∈ fdec n, (Nat.unpair m).1 ∈ Set.range ι ∧ r = rawReq m

/-- `val` lists, without repetition, the nodes of height `≤ h` (made of option codes) of the
value of the entry `n` at the coordinate code `c` and height `h`. -/
def RawValList (Aval : Set ℕ) (c h n : ℕ) (val : List (List ℕ)) : Prop :=
  val.Nodup ∧ ∀ t, t ∈ val ↔
    Nat.pair (Nat.pair (Nat.pair c h) n) (encode t) ∈ Aval ∧ t.length ≤ h ∧ t ∈ fullNodes

/-- **The tree entries read from the raw oracles.** -/
def rawEnt (ι : J ↪ ℕ) (Aent Aval Bfz : Set ℕ) (ξ : J) (h : ℕ) : Set TEntry :=
  {e | ∃ n, Nat.pair (Nat.pair (ι ξ) h) n ∈ Aent ∧ RawFrozen ι Bfz n ∧ RawReqList ι n e.1 ∧
    RawValList Aval (ι ξ) h n e.2}

theorem mem_rawEnt (ι : J ↪ ℕ) (Aent Aval Bfz : Set ℕ) (ξ : J) (h : ℕ) (e : TEntry) :
    e ∈ rawEnt ι Aent Aval Bfz ξ h ↔ ∃ n, Nat.pair (Nat.pair (ι ξ) h) n ∈ Aent ∧
      (∀ m ∈ fdec n, (Nat.unpair m).1 ∉ Set.range ι → m ∈ Bfz) ∧
      e.1.Nodup ∧ (∀ r, r ∈ e.1 ↔ ∃ m ∈ fdec n, (Nat.unpair m).1 ∈ Set.range ι ∧
        r = ((Nat.unpair m).1, Denumerable.ofNat (List ℕ) (Nat.unpair m).2)) ∧
      e.2.Nodup ∧ (∀ t, t ∈ e.2 ↔ Nat.pair (Nat.pair (Nat.pair (ι ξ) h) n) (encode t) ∈ Aval ∧
        t.length ≤ h ∧ t ∈ fullNodes) := by
  simp only [rawEnt, RawFrozen, RawReqList, RawValList, rawReq, rawNode, Set.mem_ofPred_eq,
    and_assoc]

/-! ### Finiteness -/

theorem exists_nodup_list {β : Type*} {S : Set β} (hS : S.Finite) :
    ∃ l : List β, l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S :=
  ⟨hS.toFinset.toList, Finset.nodup_toList _, fun x => by simp⟩

theorem finite_nodup_lists {β : Type*} {S : Set β} (hS : S.Finite) :
    {l : List β | l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S}.Finite := by
  classical
  refine (hS.toFinset.toList.permutations.toFinset.finite_toSet).subset ?_
  rintro l ⟨hl, hm⟩
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
  exact (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).mpr fun a => by simp [hm]

theorem finite_lists_of {T : Set ℕ} (hT : T.Finite) (h : ℕ) :
    {t : List ℕ | t.length ≤ h ∧ ∀ x ∈ t, x ∈ T}.Finite := by
  have : Finite T := hT.to_subtype
  refine ((List.finite_length_le T h).image (List.map Subtype.val)).subset ?_
  rintro t ⟨hl, hm⟩
  refine ⟨t.pmap (fun x hx => (⟨x, hx⟩ : T)) hm, by simpa using hl, ?_⟩
  rw [List.map_pmap]
  exact List.pmap_eq_self.mpr fun _ _ => rfl

/-- The nodes of height `≤ h` made of option codes are finitely many. -/
theorem finite_fullNodes (h : ℕ) : {t : List ℕ | t.length ≤ h ∧ t ∈ fullNodes}.Finite := by
  refine (finite_lists_of (T := ↑((Finset.range h).biUnion fun k => (allOpts k).image fcode))
    (Finset.finite_toSet _) h).subset ?_
  rintro t ⟨hl, hf⟩
  refine ⟨hl, fun x hx => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨k, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨fdec t[k], hf k hk, fcode_fdec _⟩⟩

theorem finite_rawReqs (ι : J ↪ ℕ) (n : ℕ) :
    {r : ℕ × List ℕ | ∃ m ∈ fdec n, (Nat.unpair m).1 ∈ Set.range ι ∧ r = rawReq m}.Finite :=
  ((fdec n).finite_toSet.image rawReq).subset (by rintro r ⟨m, hm, -, rfl⟩; exact ⟨m, hm, rfl⟩)

theorem finite_rawVals (Aval : Set ℕ) (c h n : ℕ) :
    {t : List ℕ | Nat.pair (Nat.pair (Nat.pair c h) n) (encode t) ∈ Aval ∧ t.length ≤ h ∧
      t ∈ fullNodes}.Finite :=
  (finite_fullNodes h).subset fun _ ht => ht.2

theorem exists_rawReqList (ι : J ↪ ℕ) (n : ℕ) : ∃ req, RawReqList ι n req :=
  exists_nodup_list (finite_rawReqs ι n)

theorem exists_rawValList (Aval : Set ℕ) (c h n : ℕ) : ∃ val, RawValList Aval c h n val :=
  exists_nodup_list (finite_rawVals Aval c h n)

/-- **The raw tree entries are finite**, if the entries of each table are. -/
theorem rawEnt_finite (ι : J ↪ ℕ) (Aent Aval Bfz : Set ℕ)
    (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite) (ξ : J) (h : ℕ) :
    (rawEnt ι Aent Aval Bfz ξ h).Finite := by
  refine ((hA (ι ξ) h).biUnion fun n _ => (finite_nodup_lists (finite_rawReqs ι n)).prod
    (finite_nodup_lists (finite_rawVals Aval (ι ξ) h n))).subset ?_
  rintro e ⟨n, hn, -, hr, hv⟩
  exact Set.mem_biUnion hn ⟨hr, hv⟩

/-! ### Branch nodes -/

theorem branchNode_eq_iff (y : Path J) (η : J) (s : List ℕ) :
    branchNode fcode y η s.length = s ↔ ∀ l (h : l < s.length), fcode (y (η, l)) = s[l] := by
  rw [List.ext_getElem_iff]
  simp [branchNode]

/-! ## Raw bit entries -/

/-- `bits` lists the bits of the bit entry `n` of the table of the first `j + 1` bits: bit `k`
is `true` iff `⟪⟪j, n⟫, ⟪k, 1⟫⟫ ∈ Bbit`. -/
def RawBitList (Bbit : Set ℕ) (j n : ℕ) (bits : List Bool) : Prop :=
  bits.length = j + 1 ∧
    ∀ k < j + 1, (bits.getD k false = true ↔ Nat.pair (Nat.pair j n) (Nat.pair k 1) ∈ Bbit)

/-- The bit entries of the table of the first `j + 1` bits. -/
def rawBentAt (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ) (j : ℕ) :
    Set (List (ℕ × List ℕ) × List Bool) :=
  {e | ∃ n, Nat.pair j n ∈ Bent ∧ RawFrozen ι Bfz n ∧ RawReqList ι n e.1 ∧
    RawBitList Bbit j n e.2}

/-- **The bit entries read from the raw oracles**: those deciding digit `j` are at `j + 1`. -/
def rawBent (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ) : ℕ → Set (List (ℕ × List ℕ) × List Bool)
  | 0 => ∅
  | j + 1 => rawBentAt ι Bent Bbit Bfz j

theorem rawBent_succ (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ) (j : ℕ) :
    rawBent ι Bent Bbit Bfz (j + 1) = rawBentAt ι Bent Bbit Bfz j := rfl

theorem exists_rawBitList (Bbit : Set ℕ) (j n : ℕ) : ∃ bits, RawBitList Bbit j n bits := by
  classical
  refine ⟨(List.range (j + 1)).map fun k => decide (Nat.pair (Nat.pair j n) (Nat.pair k 1) ∈ Bbit),
    by simp, fun k hk => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem rawBent_finite (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ)
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) : ∀ m, (rawBent ι Bent Bbit Bfz m).Finite
  | 0 => Set.finite_empty
  | j + 1 => by
    refine ((hB j).biUnion fun n _ => (finite_nodup_lists (finite_rawReqs ι n)).prod
      (List.finite_length_eq Bool (j + 1))).subset ?_
    rintro e ⟨n, hn, -, hr, hb⟩
    exact Set.mem_biUnion hn ⟨hr, hb.1⟩

/-- **The bit tables of the raw oracles.** -/
def rawBits (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ) (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) :
    BitData J where
  ι := ι
  bent := rawBent ι Bent Bbit Bfz
  fin := rawBent_finite ι Bent Bbit Bfz hB

/-- The raw requirement code `n` is satisfied by `y`, without order condition: the tail
requirements by the branches of `y`, the frozen ones by `Bfz`. -/
def RawSatAll (ι : J ↪ ℕ) (Bfz : Set ℕ) (y : Path J) (n : ℕ) : Prop :=
  ∀ m ∈ fdec n, ((Nat.unpair m).1 ∈ Set.range ι → ∃ η, ι η = (Nat.unpair m).1 ∧
      branchNode fcode y η (rawNode (Nat.unpair m).2).length = rawNode (Nat.unpair m).2) ∧
    ((Nat.unpair m).1 ∉ Set.range ι → m ∈ Bfz)

theorem satAll_iff_rawSatAll {ι : J ↪ ℕ} {Bfz : Set ℕ} {y : Path J} {n : ℕ}
    {req : List (ℕ × List ℕ)} (hreq : RawReqList ι n req) (hfz : RawFrozen ι Bfz n) :
    SatAll ι y req ↔ RawSatAll ι Bfz y n := by
  constructor
  · intro hs m hm
    refine ⟨fun hr => ?_, hfz m hm⟩
    obtain ⟨η, hη, hl⟩ := hs _ ((hreq.2 _).mpr ⟨m, hm, hr, rfl⟩)
    exact ⟨η, hη, (branchNode_eq_iff y η _).mpr hl⟩
  · intro hs r hr
    obtain ⟨m, hm, hrange, rfl⟩ := (hreq.2 r).mp hr
    obtain ⟨η, hη, hb⟩ := (hs m hm).1 hrange
    exact ⟨η, hη, (branchNode_eq_iff y η _).mp hb⟩

/-- **Digit `j` of the raw bits reading**: `true` iff some bit entry for digit `j` satisfied by
`y` gives it the value `1`. -/
theorem rawBits_digit_true_iff (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ)
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) (j : ℕ) (y : Path J) :
    (bitsReading (rawBits ι Bent Bbit Bfz hB)).digit j y = true ↔
      ∃ n, Nat.pair j n ∈ Bent ∧ RawSatAll ι Bfz y n ∧
        Nat.pair (Nat.pair j n) (Nat.pair j 1) ∈ Bbit := by
  rw [bitsReading_digit]
  constructor
  · rintro ⟨e, ⟨n, hn, hfz, hreq, hbits⟩, hs, hb⟩
    exact ⟨n, hn, (satAll_iff_rawSatAll hreq hfz).mp hs, (hbits.2 j (by omega)).mp hb⟩
  · rintro ⟨n, hn, hs, hb⟩
    have hfz : RawFrozen ι Bfz n := fun m hm => (hs m hm).2
    obtain ⟨req, hreq⟩ := exists_rawReqList ι n
    obtain ⟨bits, hbits⟩ := exists_rawBitList Bbit j n
    exact ⟨(req, bits), ⟨n, hn, hfz, hreq, hbits⟩, (satAll_iff_rawSatAll hreq hfz).mpr hs,
      (hbits.2 j (by omega)).mpr hb⟩

/-- If some bit entry for digit `j` is satisfied by `y` and every satisfied one gives bit `j`
the value `b`, digit `j` is `b`. -/
theorem rawBits_digit_of (ι : J ↪ ℕ) (Bent Bbit Bfz : Set ℕ)
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) {j : ℕ} {y : Path J} {b : Bool}
    (hex : ∃ n, Nat.pair j n ∈ Bent ∧ RawSatAll ι Bfz y n)
    (hall : ∀ n, Nat.pair j n ∈ Bent → RawSatAll ι Bfz y n →
      (Nat.pair (Nat.pair j n) (Nat.pair j 1) ∈ Bbit ↔ b = true)) :
    (bitsReading (rawBits ι Bent Bbit Bfz hB)).digit j y = b := by
  cases b with
  | true =>
    obtain ⟨n, hn, hs⟩ := hex
    exact (rawBits_digit_true_iff ι Bent Bbit Bfz hB j y).mpr ⟨n, hn, hs, (hall n hn hs).mpr rfl⟩
  | false =>
    by_contra hne
    obtain ⟨n, hn, hs, hb⟩ :=
      (rawBits_digit_true_iff ι Bent Bbit Bfz hB j y).mp (by simpa using hne)
    exact absurd ((hall n hn hs).mp hb) (by decide)

end Raw

/-! ## The canonical data of the raw oracles, and the semantic link -/

section Canon

variable {J : Type} [LinearOrder J]

/-- **The canonical data of the raw oracles.** -/
def rawCanon (ι : J ↪ ℕ) (L : J → ℕ)
    (few : ∀ k, ∃ F : Finset J, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1) (Aent Aval Bfz : Set ℕ)
    (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite) : CanonData J where
  ι := ι
  ent := rawEnt ι Aent Aval Bfz
  fin := rawEnt_finite ι Aent Aval Bfz hA
  L := L
  few := few

/-- The raw requirement code `n` is satisfied by `y` below `ξ`: the tail requirements by the
branches of `y` at coordinates `< ξ`, the frozen ones by `Bfz`. -/
def RawSat (ι : J ↪ ℕ) (Bfz : Set ℕ) (ξ : J) (y : Path J) (n : ℕ) : Prop :=
  ∀ m ∈ fdec n, ((Nat.unpair m).1 ∈ Set.range ι → ∃ η, ι η = (Nat.unpair m).1 ∧ η < ξ ∧
      branchNode fcode y η (rawNode (Nat.unpair m).2).length = rawNode (Nat.unpair m).2) ∧
    ((Nat.unpair m).1 ∉ Set.range ι → m ∈ Bfz)

theorem sat_iff_rawSat {ι : J ↪ ℕ} {Bfz : Set ℕ} {ξ : J} {y : Path J} {n : ℕ} {e : TEntry}
    (hreq : RawReqList ι n e.1) (hfz : RawFrozen ι Bfz n) :
    Sat fcode ι ξ y e ↔ RawSat ι Bfz ξ y n := by
  constructor
  · intro hs m hm
    refine ⟨fun hr => ?_, hfz m hm⟩
    obtain ⟨η, hη, hlt, hl⟩ := hs _ ((hreq.2 _).mpr ⟨m, hm, hr, rfl⟩)
    exact ⟨η, hη, hlt, (branchNode_eq_iff y η _).mpr hl⟩
  · intro hs r hr
    obtain ⟨m, hm, hrange, rfl⟩ := (hreq.2 r).mp hr
    obtain ⟨η, hη, hlt, hb⟩ := (hs m hm).1 hrange
    exact ⟨η, hη, hlt, (branchNode_eq_iff y η _).mp hb⟩

/-- The union of the values of the satisfied raw entries at height `h`, on nodes of height
`≤ h`. -/
theorem mem_unionVal_rawEnt (ι : J ↪ ℕ) (Aent Aval Bfz : Set ℕ) (y : Path J) (ξ : J) (h : ℕ)
    {t : List ℕ} (ht : t.length ≤ h) :
    t ∈ unionVal (Sat fcode ι ξ y) (rawEnt ι Aent Aval Bfz ξ h) ↔
      ∃ n, Nat.pair (Nat.pair (ι ξ) h) n ∈ Aent ∧ RawSat ι Bfz ξ y n ∧
        Nat.pair (Nat.pair (Nat.pair (ι ξ) h) n) (encode t) ∈ Aval ∧ t ∈ fullNodes := by
  constructor
  · rintro ⟨e, ⟨n, hn, hfz, hreq, hval⟩, hs, hte⟩
    obtain ⟨h12, -, hfull⟩ := (hval.2 t).mp hte
    exact ⟨n, hn, (sat_iff_rawSat hreq hfz).mp hs, h12, hfull⟩
  · rintro ⟨n, hn, hs, h12, hfull⟩
    have hfz : RawFrozen ι Bfz n := fun m hm => (hs m hm).2
    obtain ⟨req, hreq⟩ := exists_rawReqList ι n
    obtain ⟨val, hval⟩ := exists_rawValList Aval (ι ξ) h n
    exact ⟨(req, val), ⟨n, hn, hfz, hreq, hval⟩, (sat_iff_rawSat hreq hfz).mpr hs,
      (hval.2 t).mpr ⟨h12, ht, hfull⟩⟩

/-- **The semantic link**: the union of the values of the satisfied entries at the move
`(ξ, k)` of the canonical data of the raw oracles, on nodes of height `≤ k + 1`, read directly
from the raw oracles. -/
theorem mem_unionVal_rawCanon (ι : J ↪ ℕ) (L : J → ℕ)
    (few : ∀ k, ∃ F : Finset J, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1) (Aent Aval Bfz : Set ℕ)
    (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite) (y : Path J) (ξ : J) (k : ℕ)
    {t : List ℕ} (ht : t.length ≤ k + 1) :
    t ∈ unionVal (Sat fcode ι ξ y) ((rawCanon ι L few Aent Aval Bfz hA).ent ξ (k + 1)) ↔
      ∃ n, Nat.pair (Nat.pair (ι ξ) (k + 1)) n ∈ Aent ∧ RawSat ι Bfz ξ y n ∧
        Nat.pair (Nat.pair (Nat.pair (ι ξ) (k + 1)) n) (encode t) ∈ Aval ∧ t ∈ fullNodes :=
  mem_unionVal_rawEnt ι Aent Aval Bfz y ξ (k + 1) ht

end Canon

/-! ## Codes -/

/-- Coded `t ∈ fullNodes`. -/
def FullC (t : List ℕ) : Prop := ∀ k, k < t.length → CanonOptC k (t.getD k 0)

/-- Coded `RawFrozen` (oracle `6` the range of `ι`, `13` the frozen information). -/
def RawFrozenC (O : Oracle) (n : ℕ) : Prop :=
  ∀ m, m ∈ fdec n → (Nat.unpair m).1 ∉ O 6 → m ∈ O 13

/-- Coded `RawReqList` (oracle `6` the range of `ι`). -/
def RawReqC (O : Oracle) (n : ℕ) (req : List (ℕ × List ℕ)) : Prop :=
  req.Nodup ∧
    (∀ r, r ∈ req → ∃ m, m ∈ fdec n ∧ (Nat.unpair m).1 ∈ O 6 ∧ r.1 = (Nat.unpair m).1 ∧
      encode r.2 = (Nat.unpair m).2) ∧
    ∀ m, m ∈ fdec n → (Nat.unpair m).1 ∈ O 6 → ∃ r, r ∈ req ∧ r.1 = (Nat.unpair m).1 ∧
      encode r.2 = (Nat.unpair m).2

/-- Coded `RawValList` (oracle `12` the values). -/
def RawValC (O : Oracle) (c h n : ℕ) (val : List (List ℕ)) : Prop :=
  val.Nodup ∧
    (∀ t, t ∈ val → Nat.pair (Nat.pair (Nat.pair c h) n) (encode t) ∈ O 12 ∧ t.length ≤ h ∧
      FullC t) ∧
    ∀ t : List ℕ, Nat.pair (Nat.pair (Nat.pair c h) n) (encode t) ∈ O 12 → t.length ≤ h →
      FullC t → t ∈ val

/-- **The tree entries on codes**, in the layout of oracle `8` of `CodedCanon` (oracles `6` the
range of `ι`, `11` the tree entries, `12` the values, `13` the frozen information). -/
def RawEntC (O : Oracle) (n : ℕ) : Prop :=
  ∃ q : (ℕ × ℕ) × TEntry, n = Nat.pair (Nat.pair q.1.1 q.1.2) (encode q.2) ∧ q.1.1 ∈ O 6 ∧
    ∃ a, Nat.pair (Nat.pair q.1.1 q.1.2) a ∈ O 11 ∧ RawFrozenC O a ∧ RawReqC O a q.2.1 ∧
      RawValC O q.1.1 q.1.2 a q.2.2

/-- Coded `RawBitList` (oracle `15` the bits). -/
def RawBitsC (O : Oracle) (j n : ℕ) (bits : List Bool) : Prop :=
  bits.length = j + 1 ∧
    ∀ k, k < j + 1 → (bits.getD k false = true ↔ Nat.pair (Nat.pair j n) (Nat.pair k 1) ∈ O 15)

/-- **The bit entries on codes**, in the layout of oracle `10` of `CanonReading` (oracles `6`
the range of `ι`, `13` the frozen information, `14` the bit entries, `15` the bits). -/
def RawBitC (O : Oracle) (n : ℕ) : Prop :=
  ∃ q : ℕ × (List (ℕ × List ℕ) × List Bool), n = Nat.pair q.1 (encode q.2) ∧
    ∃ a, Nat.pair q.1 a ∈ O 14 ∧ RawFrozenC O a ∧ RawReqC O a q.2.1 ∧ RawBitsC O q.1 a q.2.2

/-! ### Arithmeticity -/

section Arith

variable {α : Type*} [Primcodable α]

theorem arith_listNodup {β : Type*} [Primcodable β] {l : α → List β} (hl : Primrec l) :
    ArithOn fun _ a => (l a).Nodup := by
  have h : ArithOn fun (_ : Oracle) (a : α) =>
      ∀ i j : ℕ, i < j → j < (l a).length → (l a)[i]? ≠ (l a)[j]? := by
    refine ArithOn.all ?_
    refine ArithOn.all ?_
    refine ArithOn.imp ?_ (ArithOn.imp ?_ (ArithOn.not ?_))
    · exact ArithOn.lt (Primrec.snd.comp Primrec.fst) Primrec.snd
    · exact ArithOn.lt Primrec.snd
        (Primrec.list_length.comp (hl.comp (Primrec.fst.comp Primrec.fst)))
    · exact ArithOn.eq (Primrec.list_getElem?.comp (hl.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
        (Primrec.list_getElem?.comp (hl.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact h.of_iff fun _ a => List.nodup_iff_getElem?_ne_getElem?.symm

theorem arith_fullC {t : α → List ℕ} (ht : Primrec t) : ArithOn fun _ a => FullC (t a) := by
  unfold FullC
  exact ArithOn.all (ArithOn.imp (ArithOn.lt Primrec.snd (Primrec.list_length.comp
    (ht.comp Primrec.fst))) (arith_canonOptC Primrec.snd
      ((Primrec.list_getD 0).comp (ht.comp Primrec.fst) Primrec.snd)))

theorem arith_rawFrozenC {n : α → ℕ} (hn : Primrec n) : ArithOn fun O a => RawFrozenC O (n a) := by
  unfold RawFrozenC
  exact ArithOn.all (ArithOn.imp (ArithOn.fmem Primrec.snd (hn.comp Primrec.fst))
    (ArithOn.imp (ArithOn.mem 6 (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).not
      (ArithOn.mem 13 Primrec.snd)))

theorem arith_rawReqC {n : α → ℕ} {req : α → List (ℕ × List ℕ)} (hn : Primrec n)
    (hreq : Primrec req) : ArithOn fun O a => RawReqC O (n a) (req a) := by
  unfold RawReqC
  refine ArithOn.and (arith_listNodup hreq) (ArithOn.and ?_ ?_)
  · refine ArithOn.all (ArithOn.imp (ArithOn.listMem Primrec.snd (hreq.comp Primrec.fst))
      (ArithOn.ex (ArithOn.and (ArithOn.fmem Primrec.snd (hn.comp (Primrec.fst.comp Primrec.fst)))
        (ArithOn.and ?_ (ArithOn.and ?_ ?_)))))
    · exact ArithOn.mem 6 (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    · exact ArithOn.eq (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    · exact ArithOn.eq (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  · refine ArithOn.all (ArithOn.imp (ArithOn.fmem Primrec.snd (hn.comp Primrec.fst))
      (ArithOn.imp (ArithOn.mem 6 (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
        (ArithOn.ex (ArithOn.and (ArithOn.listMem Primrec.snd
          (hreq.comp (Primrec.fst.comp Primrec.fst))) (ArithOn.and ?_ ?_)))))
    · exact ArithOn.eq (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
    · exact ArithOn.eq (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))

theorem arith_rawValC {c h n : α → ℕ} {val : α → List (List ℕ)} (hc : Primrec c)
    (hh : Primrec h) (hn : Primrec n) (hval : Primrec val) :
    ArithOn fun O a => RawValC O (c a) (h a) (n a) (val a) := by
  unfold RawValC
  have hk : Primrec fun p : α × List ℕ => Nat.pair (Nat.pair (Nat.pair (c p.1) (h p.1)) (n p.1))
      (encode p.2) :=
    Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec₂.natPair.comp (hc.comp Primrec.fst)
      (hh.comp Primrec.fst)) (hn.comp Primrec.fst)) (Primrec.encode.comp Primrec.snd)
  have hl : ArithOn fun (_ : Oracle) (p : α × List ℕ) => p.2.length ≤ h p.1 :=
    ArithOn.le (Primrec.list_length.comp Primrec.snd) (hh.comp Primrec.fst)
  refine ArithOn.and (arith_listNodup hval) (ArithOn.and ?_ ?_)
  · exact ArithOn.all (ArithOn.imp (ArithOn.listMem Primrec.snd (hval.comp Primrec.fst))
      (ArithOn.and (ArithOn.mem 12 hk) (ArithOn.and hl (arith_fullC Primrec.snd))))
  · exact ArithOn.all (ArithOn.imp (ArithOn.mem 12 hk) (ArithOn.imp hl
      (ArithOn.imp (arith_fullC Primrec.snd) (ArithOn.listMem Primrec.snd
        (hval.comp Primrec.fst)))))

theorem arith_rawBitsC {j n : α → ℕ} {bits : α → List Bool} (hj : Primrec j) (hn : Primrec n)
    (hbits : Primrec bits) : ArithOn fun O a => RawBitsC O (j a) (n a) (bits a) := by
  unfold RawBitsC
  refine ArithOn.and (ArithOn.eq (Primrec.list_length.comp hbits) (Primrec.succ.comp hj))
    (ArithOn.all (ArithOn.imp (ArithOn.lt Primrec.snd (Primrec.succ.comp (hj.comp Primrec.fst)))
      (ArithOn.iff (ArithOn.eq ((Primrec.list_getD false).comp (hbits.comp Primrec.fst)
        Primrec.snd) (Primrec.const true)) (ArithOn.mem 15 ?_))))
  exact Primrec₂.natPair.comp (Primrec₂.natPair.comp (hj.comp Primrec.fst) (hn.comp Primrec.fst))
    (Primrec₂.natPair.comp Primrec.snd (Primrec.const 1))

end Arith

/-- **The coded tree entries are arithmetical** in the oracles. -/
theorem arith_rawEntC : ArithOn fun O n => RawEntC O n := by
  unfold RawEntC
  have hq : Primrec fun r : (ℕ × ((ℕ × ℕ) × TEntry)) × ℕ => r.1.2 :=
    Primrec.snd.comp Primrec.fst
  refine ArithOn.ex (ArithOn.and ?_ (ArithOn.and ?_ (ArithOn.ex (ArithOn.and ?_
    (ArithOn.and ?_ (ArithOn.and ?_ ?_))))))
  · exact ArithOn.eq Primrec.fst (Primrec₂.natPair.comp (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))
  · exact ArithOn.mem 6 (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  · exact ArithOn.mem 11 (Primrec₂.natPair.comp (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.fst.comp hq)) (Primrec.snd.comp (Primrec.fst.comp hq)))
      Primrec.snd)
  · exact arith_rawFrozenC Primrec.snd
  · exact arith_rawReqC Primrec.snd (Primrec.fst.comp (Primrec.snd.comp hq))
  · exact arith_rawValC (Primrec.fst.comp (Primrec.fst.comp hq))
      (Primrec.snd.comp (Primrec.fst.comp hq)) Primrec.snd (Primrec.snd.comp (Primrec.snd.comp hq))

/-- **The coded bit entries are arithmetical** in the oracles. -/
theorem arith_rawBitC : ArithOn fun O n => RawBitC O n := by
  unfold RawBitC
  have hq : Primrec fun r : (ℕ × (ℕ × (List (ℕ × List ℕ) × List Bool))) × ℕ => r.1.2 :=
    Primrec.snd.comp Primrec.fst
  refine ArithOn.ex (ArithOn.and ?_ (ArithOn.ex (ArithOn.and ?_
    (ArithOn.and ?_ (ArithOn.and ?_ ?_)))))
  · exact ArithOn.eq Primrec.fst (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))
  · exact ArithOn.mem 14 (Primrec₂.natPair.comp (Primrec.fst.comp hq) Primrec.snd)
  · exact arith_rawFrozenC Primrec.snd
  · exact arith_rawReqC Primrec.snd (Primrec.fst.comp (Primrec.snd.comp hq))
  · exact arith_rawBitsC (Primrec.fst.comp hq) Primrec.snd (Primrec.snd.comp (Primrec.snd.comp hq))

/-! ### The coded entries are the entries -/

section Sem

variable {J : Type} {O : Oracle}

theorem fullC_iff (t : List ℕ) : FullC t ↔ t ∈ fullNodes := by
  unfold FullC fullNodes
  simp only [Set.mem_ofPred_eq, canonOptC_iff]
  refine forall_congr' fun k => ⟨fun h hk => ?_, fun h hk => ?_⟩
  · have := h hk
    rwa [List.getD_eq_getElem _ _ hk] at this
  · rw [List.getD_eq_getElem _ _ hk]
    exact h hk

theorem rawFrozenC_iff {ι : J ↪ ℕ} {Bfz : Set ℕ} (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO13 : O 13 = Bfz) (n : ℕ) : RawFrozenC O n ↔ RawFrozen ι Bfz n := by
  subst hO13
  unfold RawFrozenC RawFrozen
  simp only [hO6, Set.mem_range]

theorem rawReqC_iff {ι : J ↪ ℕ} (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m) (n : ℕ)
    (req : List (ℕ × List ℕ)) : RawReqC O n req ↔ RawReqList ι n req := by
  have h6 : ∀ m, m ∈ O 6 ↔ m ∈ Set.range ι := fun m => (hO6 m).trans Set.mem_range.symm
  unfold RawReqC RawReqList
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ r => ⟨fun hr => ?_, fun hr => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm, hm6, e1, e2⟩ := h1 r hr
    exact ⟨m, hm, (h6 _).mp hm6, (eq_rawReq_iff r m).mpr ⟨e1, e2⟩⟩
  · obtain ⟨m, hm, hrange, rfl⟩ := hr
    obtain ⟨r', hr', e1, e2⟩ := h2 m hm ((h6 _).mpr hrange)
    rwa [← (eq_rawReq_iff r' m).mpr ⟨e1, e2⟩]
  · intro r hr
    obtain ⟨m, hm, hrange, rfl⟩ := (h r).mp hr
    exact ⟨m, hm, (h6 _).mpr hrange, rfl, encode_rawNode _⟩
  · intro m hm hm6
    exact ⟨rawReq m, (h _).mpr ⟨m, hm, (h6 _).mp hm6, rfl⟩, rfl, encode_rawNode _⟩

theorem rawValC_iff {Aval : Set ℕ} (hO12 : O 12 = Aval) (c h n : ℕ) (val : List (List ℕ)) :
    RawValC O c h n val ↔ RawValList Aval c h n val := by
  subst hO12
  unfold RawValC RawValList
  simp only [fullC_iff]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ t => ⟨h1 t, fun ⟨a, b, d⟩ => h2 t a b d⟩,
    fun h => ⟨fun t => (h t).mp, fun t a b d => (h t).mpr ⟨a, b, d⟩⟩⟩

theorem rawBitsC_iff {Bbit : Set ℕ} (hO15 : O 15 = Bbit) (j n : ℕ) (bits : List Bool) :
    RawBitsC O j n bits ↔ RawBitList Bbit j n bits := by
  subst hO15
  rfl

/-- **The coded tree entries are the raw entries**, in the layout of oracle `8` of
`CodedCanon`. -/
theorem rawEntC_iff {ι : J ↪ ℕ} {Aent Aval Bfz : Set ℕ} (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO11 : O 11 = Aent) (hO12 : O 12 = Aval) (hO13 : O 13 = Bfz) (n : ℕ) :
    RawEntC O n ↔ ∃ (ξ : J) (h : ℕ) (e : TEntry),
      n = Nat.pair (Nat.pair (ι ξ) h) (encode e) ∧ e ∈ rawEnt ι Aent Aval Bfz ξ h := by
  constructor
  · rintro ⟨⟨⟨c, h⟩, e⟩, rfl, hc, a, ha, hfz, hreq, hval⟩
    obtain ⟨ξ, rfl⟩ := (hO6 c).mp hc
    exact ⟨ξ, h, e, rfl, a, hO11 ▸ ha, (rawFrozenC_iff hO6 hO13 a).mp hfz,
      (rawReqC_iff hO6 a e.1).mp hreq, (rawValC_iff hO12 _ h a e.2).mp hval⟩
  · rintro ⟨ξ, h, e, rfl, a, ha, hfz, hreq, hval⟩
    exact ⟨⟨⟨ι ξ, h⟩, e⟩, rfl, (hO6 _).mpr ⟨ξ, rfl⟩, a, hO11 ▸ ha,
      (rawFrozenC_iff hO6 hO13 a).mpr hfz, (rawReqC_iff hO6 a e.1).mpr hreq,
      (rawValC_iff hO12 _ h a e.2).mpr hval⟩

/-- **The coded bit entries are the raw bit entries**, in the layout of oracle `10` of
`CanonReading`. -/
theorem rawBitC_iff {ι : J ↪ ℕ} {Bent Bbit Bfz : Set ℕ} (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO13 : O 13 = Bfz) (hO14 : O 14 = Bent) (hO15 : O 15 = Bbit) (n : ℕ) :
    RawBitC O n ↔ ∃ (j : ℕ) (e : List (ℕ × List ℕ) × List Bool),
      n = Nat.pair j (encode e) ∧ e ∈ rawBent ι Bent Bbit Bfz (j + 1) := by
  constructor
  · rintro ⟨⟨j, e⟩, rfl, a, ha, hfz, hreq, hbits⟩
    exact ⟨j, e, rfl, a, hO14 ▸ ha, (rawFrozenC_iff hO6 hO13 a).mp hfz,
      (rawReqC_iff hO6 a e.1).mp hreq, (rawBitsC_iff hO15 j a e.2).mp hbits⟩
  · rintro ⟨j, e, rfl, a, ha, hfz, hreq, hbits⟩
    exact ⟨⟨j, e⟩, rfl, a, hO14 ▸ ha, (rawFrozenC_iff hO6 hO13 a).mpr hfz,
      (rawReqC_iff hO6 a e.1).mpr hreq, (rawBitsC_iff hO15 j a e.2).mpr hbits⟩

end Sem

/-! ## Row and digit codes in the raw oracles -/

/-- The oracles with slot `8` replaced by the coded tree entries. -/
def rawOracleT (O : Oracle) : Oracle := Function.update O 8 {m | RawEntC O m}

/-- The oracles with slot `10` replaced by the coded bit entries. -/
def rawOracleB (O : Oracle) : Oracle := Function.update O 10 {m | RawBitC O m}

/-- **The row code of the canonical tables of the raw oracles**, coded (oracles `5` the order
of the coordinates, `6` the range of `ι`, `9` the activation levels, `11, 12, 13` raw). -/
def RawRowC (O : Oracle) (n : ℕ) : Prop := RowC CanonEvC 6 (rawOracleT O) n

/-- **The digit code of the avoiding reading of the raw bits**, coded (oracles `6` the range of
`ι`, `13, 14, 15` raw; `c₀` the code of the avoided coordinate). -/
def RawDigitC (c₀ k₀ : ℕ) (O : Oracle) (n : ℕ) : Prop :=
  DigitC (AvoidEvD c₀ k₀) 6 (rawOracleB O) n

theorem arith_rawOracleT (i : ℕ) : Arith fun O n => n ∈ rawOracleT O i := by
  by_cases hi : i = 8
  · subst hi
    exact arith_rawEntC.toArith.congr fun O n => by simp [rawOracleT]
  · exact (Arith.mem i Primrec.id).congr fun O n => by simp [rawOracleT, hi]

theorem arith_rawOracleB (i : ℕ) : Arith fun O n => n ∈ rawOracleB O i := by
  by_cases hi : i = 10
  · subst hi
    exact arith_rawBitC.toArith.congr fun O n => by simp [rawOracleB]
  · exact (Arith.mem i Primrec.id).congr fun O n => by simp [rawOracleB, hi]

/-- **The row code of the raw canonical tables is arithmetical** in the oracles. -/
theorem arith_rawRowC : ArithOn fun O n => RawRowC O n :=
  arith_rowCode_canon.subst rawOracleT arith_rawOracleT

/-- **The digit code of the raw avoiding reading is arithmetical** in the oracles, uniformly in
`(c₀, k₀)`. -/
theorem arith_rawDigitC (c₀ k₀ : ℕ) : ArithOn fun O n => RawDigitC c₀ k₀ O n :=
  (arith_digitCode_avoid c₀ k₀).subst rawOracleB arith_rawOracleB

section Final

variable {J : Type} {O : Oracle}

/-- **The coded row code is the row code of the canonical tables of the raw oracles.** -/
theorem rawRowC_iff [LinearOrder J] (ι : J ↪ ℕ) (L : J → ℕ)
    (few : ∀ k, ∃ F : Finset J, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1) {Aent Aval Bfz : Set ℕ}
    (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite)
    (hO5 : ∀ η ξ, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ) (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO9 : ∀ ξ l, Nat.pair (ι ξ) l ∈ O 9 ↔ L ξ = l) (hO11 : O 11 = Aent) (hO12 : O 12 = Aval)
    (hO13 : O 13 = Bfz) (n : ℕ) :
    RawRowC O n ↔ n ∈ rowCode ι (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) := by
  have e5 : rawOracleT O 5 = O 5 := Function.update_of_ne (by decide) _ _
  have e6 : rawOracleT O 6 = O 6 := Function.update_of_ne (by decide) _ _
  have e9 : rawOracleT O 9 = O 9 := Function.update_of_ne (by decide) _ _
  have e8 : rawOracleT O 8 = {m | RawEntC O m} := Function.update_self _ _ _
  refine rowCode_canon_iff (rawCanon ι L few Aent Aval Bfz hA) ?_ ?_ ?_ ?_ n
  · rw [e5]; exact hO5
  · rw [e6]; exact hO6
  · intro m
    rw [e8]
    exact rawEntC_iff hO6 hO11 hO12 hO13 m
  · rw [e9]; exact hO9

/-- **The coded digit code is the digit code of the avoiding reading of the raw bits**, for the
avoided coordinate `i₀` (code `ι i₀`) and the starting level `k₀`. -/
theorem rawDigitC_iff [LinearOrder J] (ι : J ↪ ℕ) {Bent Bbit Bfz : Set ℕ}
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO13 : O 13 = Bfz) (hO14 : O 14 = Bent) (hO15 : O 15 = Bbit) (i₀ : J) (k₀ n : ℕ) :
    RawDigitC (ι i₀) k₀ O n ↔
      n ∈ digitCode ι (avoidReading (bitsReading (rawBits ι Bent Bbit Bfz hB)) i₀ k₀) := by
  have e6 : rawOracleB O 6 = O 6 := Function.update_of_ne (by decide) _ _
  have e10 : rawOracleB O 10 = {m | RawBitC O m} := Function.update_self _ _ _
  refine digitCode_avoid_iff (rawBits ι Bent Bbit Bfz hB) ?_ ?_ i₀ k₀ n
  · rw [e6]; exact hO6
  · intro m
    rw [e10]
    exact rawBitC_iff hO6 hO13 hO14 hO15 m

end Final

end E1154.CTM
