import Mathlib
import E1154.CTM.CodedCanon
import E1154.CTM.CodedClosure

/-!
# A total decoder of table systems from sets of naturals (WP3b)

A dense set of the forcing proof quantifies over table systems `T'` coded in a model by their
row codes (`RowCode.rowCode`). To make this quantifier definable, every set of naturals `X`
is decoded to a table system `decodeTables ι X`, and row codes decode to their own tables
(`decodeTables_rowCode`), so that "for every table system" becomes "for every set of naturals".

The decoder works at the move `μ` with code `m = mcode ι μ` as follows. A list `L` of codes
of moves below `μ` is *adequate* (`DecAdeq`) if for every coded piece `b` the piece
`decKey L b` (the values of `b` at the codes of `L`, in the order of `L`) carries in `X` a
code `F` of a nonempty family of options of level `μ.2` (`DecGood`). The decoder takes the
adequate list of least code (`decSel`, or `[]` if there is none) and offers, at the path `x`,
the family with the least good code at the piece of `x` on that list, or `{∅}` if there is none
(`decRd`, `decOffer`). The offer is based on the moves of the selected list, so it is a valid
table system for every `X`. For the row code of `T` the list of a base of `T` at `μ` is
adequate, and at an adequate list every good code is the code of the offer of `T`, since the
path is consistent with its own piece.

On codes (`DecEvC`), with oracles `5` the order of the coordinates
(`⟪ι η, ι ξ⟫ ∈ O 5 ↔ η < ξ`), `6` the range of `ι` and `7` the set `X`, the selection is a
least-element clause over lists of naturals and the reading a least-element clause over
naturals, so the coded offer on canonical paths is arithmetical uniformly in the oracles
(`arith_decEvC`) and equal to the decoded offer (`decEvC_iff`). By `RowCodeGen.rowC_iff` and
`arith_rowC` the row code of the decoded tables is arithmetical in `X` (`rowCode_decode_iff`,
`arith_rowCode_decode`).

Search record (26 Dec 2026): core `Tables` (`Tables`, `IsOpt`), `Arena` (`Based`), `Norm`
(`allOpts`); WP5's `RowCode` (`mcode`, `mcode_injective`, `mcode_level`, `Cons`, `rowCode`),
`FinCode` (`fdec`, `gdec`, `fcode_fdec`, `fdec_fcode`, `gdec_gcode`, `mem_gdec'`,
`ArithOn.fmem`), `CodedGame` (`gcode_gdec`), `CodedClosure` (`mltC`, `arith_mltC`), `Arith`
(`ArithOn` combinators); WP3b's `RowCodeGen` (`vOf`, `pathOf`, `exists_mcode_of_isMoveCode`,
`FunAsg`, `RowC`, `rowC_iff`, `arith_rowC`) and `CodedCanon` (`primrec_vOf`, `vOf_eq_foldr`,
`CanonOptC`, `arith_canonOptC`). No existing file decodes arbitrary sets of naturals to table
systems; Mathlib's `Denumerable (List ℕ)` gives the least-code selection of lists.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154 Erdos1154.Arena

/-! ## Least elements -/

/-- The least natural with a property, or a default. -/
noncomputable def decFind (P : ℕ → Prop) (d : ℕ) : ℕ := by
  classical exact if h : ∃ n, P n then Nat.find h else d

theorem decFind_eq_iff (P : ℕ → Prop) (d n : ℕ) : decFind P d = n ↔
    (P n ∧ ∀ n' < n, ¬ P n') ∨ (n = d ∧ ∀ n', ¬ P n') := by
  classical
  unfold decFind
  split_ifs with h
  · constructor
    · rintro rfl
      exact Or.inl ⟨Nat.find_spec h, fun n' hn' => Nat.find_min h hn'⟩
    · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
      · exact le_antisymm (Nat.find_min' h h1) (not_lt.mp fun hlt => h2 _ hlt (Nat.find_spec h))
      · exact absurd (Nat.find_spec h) (h2 _)
  · push Not at h
    constructor
    · rintro rfl; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨h1, -⟩ | ⟨rfl, -⟩)
      · exact absurd h1 (h n)
      · rfl

theorem decFind_spec {P : ℕ → Prop} (d : ℕ) (h : ∃ n, P n) : P (decFind P d) := by
  rcases (decFind_eq_iff P d _).mp rfl with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact h1
  · obtain ⟨n, hn⟩ := h
    exact absurd hn (h2 n)

/-- The list of naturals of least code with a property, or `[]`. -/
noncomputable def decLeast (P : List ℕ → Prop) : List ℕ :=
  Denumerable.ofNat (List ℕ) (decFind (fun n => P (Denumerable.ofNat (List ℕ) n)) 0)

theorem eq_decLeast_iff (P : List ℕ → Prop) (L : List ℕ) : L = decLeast P ↔
    (P L ∧ ∀ L' : List ℕ, encode L' < encode L → ¬ P L') ∨ (L = [] ∧ ∀ L' : List ℕ, ¬ P L') := by
  have e : L = decLeast P ↔ decFind (fun n => P (Denumerable.ofNat (List ℕ) n)) 0 = encode L := by
    unfold decLeast
    constructor
    · rintro rfl; rw [Denumerable.encode_ofNat]
    · intro h; rw [h, Denumerable.ofNat_encode]
  rw [e, decFind_eq_iff, Denumerable.ofNat_encode]
  have h1 : (∀ n' < encode L, ¬ P (Denumerable.ofNat (List ℕ) n')) ↔
      ∀ L' : List ℕ, encode L' < encode L → ¬ P L' := by
    constructor
    · intro h L' hL'
      have := h _ hL'
      rwa [Denumerable.ofNat_encode] at this
    · intro h n' hn'
      exact h _ (by rwa [Denumerable.encode_ofNat])
  have h2 : (∀ n', ¬ P (Denumerable.ofNat (List ℕ) n')) ↔ ∀ L' : List ℕ, ¬ P L' := by
    constructor
    · intro h L'
      have := h (encode L')
      rwa [Denumerable.ofNat_encode] at this
    · intro h n'
      exact h _
  have h3 : encode L = 0 ↔ L = [] := by
    constructor
    · intro h
      apply encode_injective
      rw [h]
      rfl
    · rintro rfl; rfl
  rw [h1, h2, h3]

theorem decLeast_spec {P : List ℕ → Prop} (h : ∃ L, P L) : P (decLeast P) := by
  rcases (eq_decLeast_iff P _).mp rfl with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact h1
  · obtain ⟨L, hL⟩ := h
    exact absurd hL (h2 L)

/-! ## Pieces on lists of codes -/

section Pieces

variable {I : Type} (ι : I ↪ ℕ)

/-- The code of the option of a path at the move with code `k` (`0` if `k` codes no move). -/
noncomputable def decVal (x : Path I) (k : ℕ) : ℕ := by
  classical exact if h : ∃ ν, mcode ι ν = k then fcode (x (Classical.choose h)) else 0

theorem decVal_mcode (x : Path I) (ν : Move I) : decVal ι x (mcode ι ν) = fcode (x ν) := by
  unfold decVal
  split_ifs with h
  · rw [mcode_injective ι (Classical.choose_spec h)]
  · exact absurd ⟨ν, rfl⟩ h

/-- The coded piece of a path on a list of move codes, in the order of the list. -/
noncomputable def decPiece (x : Path I) (L : List ℕ) : Asg := L.map fun k => (k, decVal ι x k)

theorem cons_decPiece (x : Path I) (L : List ℕ) : Cons ι (decPiece ι x L) x := by
  intro p hp μ hμ
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  subst hμ
  exact (decVal_mcode ι x μ).symm

/-- The piece of the canonical path of `b` on a list of codes: the values of `b` at the codes
of `L`, in the order of `L`. -/
def decKey (L : List ℕ) (b : Asg) : Asg := L.map fun k => (k, vOf b k)

theorem vOf_map_pair (f : ℕ → ℕ) {L : List ℕ} {k : ℕ} (hk : k ∈ L) :
    vOf (L.map fun k => (k, f k)) k = f k := by
  induction L with
  | nil => simp at hk
  | cons k' L ih =>
    rw [vOf_eq_foldr] at ih ⊢
    simp only [List.map_cons, List.foldr_cons]
    by_cases h : k' = k
    · subst h; simp
    · simp only [h, ↓reduceIte]
      exact ih ((List.mem_cons.mp hk).resolve_left (Ne.symm h))

theorem decKey_decPiece (x : Path I) (L : List ℕ) : decKey L (decPiece ι x L) = decPiece ι x L :=
  List.map_congr_left fun k hk => by rw [decPiece, vOf_map_pair _ hk]

theorem decPiece_pathOf {L : List ℕ} (hL : ∀ k ∈ L, ∃ ν : Move I, mcode ι ν = k) (b : Asg) :
    decPiece ι (pathOf ι b) L = decKey L b := by
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨ν, rfl⟩ := hL k hk
  rw [decVal_mcode]
  unfold pathOf
  rw [fcode_fdec]

theorem primrec_decKey {α : Type*} [Primcodable α] {L : α → List ℕ} {b : α → Asg}
    (hL : Primrec L) (hb : Primrec b) : Primrec fun a => decKey (L a) (b a) :=
  Primrec.list_map hL (Primrec.pair Primrec.snd
    (primrec_vOf.comp (hb.comp Primrec.fst) Primrec.snd)).to₂

end Pieces

/-! ## Families read from a set -/

/-- `F` codes a nonempty family of options of level `k`. -/
def DecFam (k F : ℕ) : Prop := 0 < F ∧ ∀ s, s ∈ fdec F → CanonOptC k s

theorem decFam_gdec {k F : ℕ} (h : DecFam k F) :
    (gdec F).Nonempty ∧ ∀ S ∈ gdec F, IsOpt k S := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, fun S hS => ?_⟩
  · have hne : (fdec F).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have := fcode_fdec F
      rw [he] at this
      simp [fcode] at this
      omega
    exact hne.image _
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hS
    exact h1 s hs

theorem decFam_gcode {k : ℕ} {G : Finset Opt} (hne : G.Nonempty) (hG : ∀ S ∈ G, IsOpt k S) :
    DecFam k (gcode G) := by
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, fun s hs => ?_⟩
  · have hg : gdec (gcode G) = gdec 0 := by rw [h0]
    rw [gdec_gcode] at hg
    have h0' : gdec 0 = ∅ := by simp [gdec, fdec]
    rw [h0'] at hg
    exact hne.ne_empty hg
  · have := mem_gdec'.mpr hs
    rw [gdec_gcode] at this
    exact hG _ this

theorem decFam_one (k : ℕ) : DecFam k 1 := by
  have h1 : gcode ({∅} : Finset Opt) = 1 := by simp [gcode, fcode]
  rw [← h1]
  refine decFam_gcode (Finset.singleton_nonempty _) fun S hS => ?_
  rw [Finset.mem_singleton.mp hS]
  exact ⟨fun w hw => absurd hw (Finset.notMem_empty w), by simp⟩

/-- `F` is attached in `X` to the key `(m, a)` and codes a family that may be offered at the
level `(unpair m).2` of the move coded `m`. -/
def DecGood (X : Set ℕ) (m : ℕ) (a : Asg) (F : ℕ) : Prop :=
  Nat.pair (encode (m, a)) F ∈ X ∧ DecFam (Nat.unpair m).2 F

/-- The code read from `X` at a key: the least good code, or `1`, the code of `{∅}`. -/
noncomputable def decRd (X : Set ℕ) (m : ℕ) (a : Asg) : ℕ := decFind (DecGood X m a) 1

theorem decFam_decRd (X : Set ℕ) (m : ℕ) (a : Asg) : DecFam (Nat.unpair m).2 (decRd X m a) := by
  by_cases h : ∃ F, DecGood X m a F
  · exact (decFind_spec 1 h).2
  · have : decRd X m a = 1 := by
      unfold decRd
      rw [decFind_eq_iff]
      exact Or.inr ⟨rfl, fun F hF => h ⟨F, hF⟩⟩
    rw [this]
    exact decFam_one _

/-- Every canonical path has a good code at its piece on `L`. -/
def DecAdeq (X : Set ℕ) (m : ℕ) (L : List ℕ) : Prop := ∀ b : Asg, ∃ F, DecGood X m (decKey L b) F

/-! ## The decoder -/

section Decoder

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ)

/-- Every entry of `L` is the code of a move below `μ`. -/
def DecAdm (μ : Move I) (L : List ℕ) : Prop := ∀ k ∈ L, ∃ ν, mcode ι ν = k ∧ mlt ν μ

/-- The selected list at `μ`: the admissible adequate list of least code, or `[]`. -/
noncomputable def decSel (X : Set ℕ) (μ : Move I) : List ℕ :=
  decLeast fun L => DecAdm ι μ L ∧ DecAdeq X (mcode ι μ) L

theorem decAdm_decSel (X : Set ℕ) (μ : Move I) : DecAdm ι μ (decSel ι X μ) := by
  rcases (eq_decLeast_iff _ _).mp (rfl : decSel ι X μ = decSel ι X μ) with ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩
  · exact h
  · rw [h]
    intro k hk
    simp at hk

/-- The decoded offer. -/
noncomputable def decOffer (X : Set ℕ) (μ : Move I) (x : Path I) : Finset Opt :=
  gdec (decRd X (mcode ι μ) (decPiece ι x (decSel ι X μ)))

theorem based_decOffer (X : Set ℕ) (μ : Move I) : Based mlt μ (decOffer ι X μ) := by
  classical
  refine ⟨(decSel ι X μ).toFinset.preimage (mcode ι) (mcode_injective ι).injOn,
    fun ν hν => ?_, fun x y hxy => ?_⟩
  · rw [Finset.mem_preimage, List.mem_toFinset] at hν
    obtain ⟨ν', he, hlt⟩ := decAdm_decSel ι X μ _ hν
    rwa [← mcode_injective ι he]
  · unfold decOffer decPiece
    congr 2
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨ν, rfl, -⟩ := decAdm_decSel ι X μ k hk
    rw [decVal_mcode, decVal_mcode,
      hxy ν (by rw [Finset.mem_preimage, List.mem_toFinset]; exact hk)]

theorem decFam_decOffer (X : Set ℕ) (μ : Move I) (x : Path I) :
    (decOffer ι X μ x).Nonempty ∧ ∀ S ∈ decOffer ι X μ x, IsOpt μ.2 S := by
  have h := decFam_decRd X (mcode ι μ) (decPiece ι x (decSel ι X μ))
  rw [mcode_level] at h
  exact decFam_gdec h

/-- **The decoder**: a table system for every set of naturals. -/
noncomputable def decodeTables (X : Set ℕ) : Tables I where
  offer := decOffer ι X
  based := based_decOffer ι X
  nonempty μ x := (decFam_decOffer ι X μ x).1
  isOpt μ x := (decFam_decOffer ι X μ x).2

theorem decodeTables_offer (X : Set ℕ) (μ : Move I) (x : Path I) :
    (decodeTables ι X).offer μ x = decOffer ι X μ x := rfl

/-- Table systems with the same offers are equal. -/
theorem tables_eq_of_offer {T T' : Tables I} (h : T.offer = T'.offer) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- **Row codes decode to their tables.** -/
theorem decodeTables_rowCode (T : Tables I) : decodeTables ι (rowCode ι T) = T := by
  refine tables_eq_of_offer (funext fun μ => funext fun x => ?_)
  rw [decodeTables_offer]
  obtain ⟨S, hS, hSe⟩ := T.based μ
  have hex : ∃ L, DecAdm ι μ L ∧ DecAdeq (rowCode ι T) (mcode ι μ) L := by
    refine ⟨S.toList.map (mcode ι), fun k hk => ?_,
      fun b => ⟨gcode (T.offer μ (pathOf ι b)), ⟨μ, _, _, rfl, fun y hy => ?_⟩, ?_⟩⟩
    · obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hk
      exact ⟨ν, rfl, hS ν (Finset.mem_toList.mp hν)⟩
    · congr 1
      refine hSe _ _ fun ν hν => fcode_injective ?_
      have hmem : (mcode ι ν, vOf b (mcode ι ν)) ∈ decKey (S.toList.map (mcode ι)) b :=
        List.mem_map.mpr ⟨mcode ι ν, List.mem_map.mpr ⟨ν, Finset.mem_toList.mpr hν, rfl⟩, rfl⟩
      rw [hy _ hmem ν rfl]
      unfold pathOf
      rw [fcode_fdec]
    · rw [mcode_level]
      exact decFam_gcode (T.nonempty μ _) (T.isOpt μ _)
  obtain ⟨-, hadq⟩ : DecAdm ι μ (decSel ι (rowCode ι T) μ) ∧
      DecAdeq (rowCode ι T) (mcode ι μ) (decSel ι (rowCode ι T) μ) := decLeast_spec hex
  obtain ⟨F, hF⟩ := hadq (decPiece ι x (decSel ι (rowCode ι T) μ))
  rw [decKey_decPiece] at hF
  obtain ⟨⟨μ', a', F', he, hval⟩, -⟩ := decFind_spec 1 ⟨F, hF⟩
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp he
  obtain ⟨h3, h4⟩ := Prod.ext_iff.mp (encode_injective h1)
  obtain rfl := mcode_injective ι h3
  have hx : Cons ι a' x := by
    have h4' : decPiece ι x (decSel ι (rowCode ι T) μ) = a' := h4
    rw [← h4']
    exact cons_decPiece ι x _
  unfold decOffer
  rw [show decRd (rowCode ι T) (mcode ι μ) (decPiece ι x (decSel ι (rowCode ι T) μ)) =
    gcode (T.offer μ x) from h2.trans (hval x hx).symm, gdec_gcode]

end Decoder

/-! ## The decoder on codes -/

/-- Admissibility on codes: every entry of `L` codes a move (oracle `6`, the range of `ι`)
below the move coded `m` (oracle `5`, the order). -/
def DecAdmC (O : Oracle) (m : ℕ) (L : List ℕ) : Prop :=
  ∀ k, k ∈ L → (Nat.unpair k).1 ∈ O 6 ∧ mltC O k m

/-- The selected list on codes (oracle `7`, the set `X`). -/
def DecSelC (O : Oracle) (m : ℕ) (L : List ℕ) : Prop :=
  ((DecAdmC O m L ∧ DecAdeq (O 7) m L) ∧
      ∀ L' : List ℕ, encode L' < encode L → ¬ (DecAdmC O m L' ∧ DecAdeq (O 7) m L')) ∨
    (L = [] ∧ ∀ L' : List ℕ, ¬ (DecAdmC O m L' ∧ DecAdeq (O 7) m L'))

/-- The read code on codes. -/
def DecRdC (O : Oracle) (m : ℕ) (a : Asg) (F : ℕ) : Prop :=
  (DecGood (O 7) m a F ∧ ∀ F' < F, ¬ DecGood (O 7) m a F') ∨
    (F = 1 ∧ ∀ F', ¬ DecGood (O 7) m a F')

/-- **The decoded offer on codes**: the offer at the move coded `m` on the canonical path of
`b` has code `F`. -/
def DecEvC (O : Oracle) (m : ℕ) (b : Asg) (F : ℕ) : Prop :=
  ∃ L : List ℕ, DecSelC O m L ∧ DecRdC O m (decKey L b) F

/-! ### Arithmeticity -/

section Arith

variable {α : Type*} [Primcodable α]

theorem arith_decFam {k F : α → ℕ} (hk : Primrec k) (hF : Primrec F) :
    ArithOn fun _ a => DecFam (k a) (F a) := by
  unfold DecFam
  exact ArithOn.and (ArithOn.lt (Primrec.const 0) hF)
    (ArithOn.all (ArithOn.imp (ArithOn.fmem Primrec.snd (hF.comp Primrec.fst))
      (arith_canonOptC (hk.comp Primrec.fst) Primrec.snd)))

theorem arith_decGood {m : α → ℕ} {a : α → Asg} {F : α → ℕ} (hm : Primrec m) (ha : Primrec a)
    (hF : Primrec F) : ArithOn fun O x => DecGood (O 7) (m x) (a x) (F x) := by
  unfold DecGood
  exact ArithOn.and
    (ArithOn.mem 7 (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.pair hm ha)) hF))
    (arith_decFam (Primrec.snd.comp (Primrec.unpair.comp hm)) hF)

theorem arith_decAdeq {m : α → ℕ} {L : α → List ℕ} (hm : Primrec m) (hL : Primrec L) :
    ArithOn fun O x => DecAdeq (O 7) (m x) (L x) := by
  unfold DecAdeq
  exact ArithOn.all (ArithOn.ex (arith_decGood (hm.comp (Primrec.fst.comp Primrec.fst))
    (primrec_decKey (hL.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
    Primrec.snd))

theorem arith_decAdmC {m : α → ℕ} {L : α → List ℕ} (hm : Primrec m) (hL : Primrec L) :
    ArithOn fun O x => DecAdmC O (m x) (L x) := by
  unfold DecAdmC
  exact ArithOn.all (ArithOn.imp (ArithOn.listMem Primrec.snd (hL.comp Primrec.fst))
    (ArithOn.and (ArithOn.mem 6 (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (arith_mltC.comp (Primrec.pair Primrec.snd (hm.comp Primrec.fst)))))

theorem arith_decRdC {m : α → ℕ} {a : α → Asg} {F : α → ℕ} (hm : Primrec m) (ha : Primrec a)
    (hF : Primrec F) : ArithOn fun O x => DecRdC O (m x) (a x) (F x) := by
  unfold DecRdC
  have hg := (arith_decGood (hm.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd).not
  exact ArithOn.or (ArithOn.and (arith_decGood hm ha hF) (ArithOn.ball hF hg))
    (ArithOn.and (ArithOn.eq hF (Primrec.const 1)) (ArithOn.all hg))

end Arith

theorem arith_decSelC : ArithOn fun O (p : ℕ × List ℕ) => DecSelC O p.1 p.2 := by
  unfold DecSelC
  have hP : ArithOn fun O (q : (ℕ × List ℕ) × List ℕ) =>
      DecAdmC O q.1.1 q.2 ∧ DecAdeq (O 7) q.1.1 q.2 :=
    ArithOn.and (arith_decAdmC (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (arith_decAdeq (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine ArithOn.or (ArithOn.and (ArithOn.and (arith_decAdmC Primrec.fst Primrec.snd)
    (arith_decAdeq Primrec.fst Primrec.snd)) (ArithOn.all (ArithOn.imp ?_ hP.not)))
    (ArithOn.and (ArithOn.eq Primrec.snd (Primrec.const [])) (ArithOn.all hP.not))
  exact ArithOn.lt (Primrec.encode.comp Primrec.snd) (Primrec.encode.comp (Primrec.snd.comp
    Primrec.fst))

/-- **The coded decoded offer is arithmetical**, uniformly in the oracles. -/
theorem arith_decEvC : ArithOn fun O (t : ℕ × Asg × ℕ) => DecEvC O t.1 t.2.1 t.2.2 := by
  unfold DecEvC
  refine ArithOn.ex (ArithOn.and ?_ ?_)
  · exact arith_decSelC.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  · exact arith_decRdC (Primrec.fst.comp Primrec.fst)
      (primrec_decKey Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))

/-- **The row code of the decoded tables is arithmetical** in the oracles. -/
theorem arith_rowCode_decode : ArithOn fun O n => RowC DecEvC 6 O n :=
  arith_rowC arith_decEvC 6

/-! ### The coded offer is the decoded offer -/

section Sem

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ) {O : Oracle}

theorem decAdmC_iff (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (μ : Move I) (L : List ℕ) :
    DecAdmC O (mcode ι μ) L ↔ DecAdm ι μ L := by
  have hlt : ∀ ν, mltC O (mcode ι ν) (mcode ι μ) ↔ mlt ν μ := fun ν => by
    unfold mltC mcode mlt
    simp only [Nat.unpair_pair, hO5, Prod.lex_def, ι.injective.eq_iff]
  unfold DecAdmC DecAdm
  refine forall₂_congr fun k _ => ⟨fun ⟨h6, h⟩ => ?_, fun ⟨ν, hν, h⟩ => ?_⟩
  · obtain ⟨ν, rfl⟩ := exists_mcode_of_isMoveCode ι ((hO6 _).mp h6)
    exact ⟨ν, rfl, (hlt ν).mp h⟩
  · subst hν
    exact ⟨(hO6 _).mpr ⟨ν.1, by simp [mcode]⟩, (hlt ν).mpr h⟩

theorem decSelC_iff {X : Set ℕ} (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (μ : Move I) (L : List ℕ) :
    DecSelC O (mcode ι μ) L ↔ L = decSel ι X μ := by
  have hP : (fun L => DecAdmC O (mcode ι μ) L ∧ DecAdeq (O 7) (mcode ι μ) L) =
      fun L => DecAdm ι μ L ∧ DecAdeq X (mcode ι μ) L := by
    funext L
    rw [decAdmC_iff ι hO5 hO6, hO7]
  unfold decSel
  rw [← hP, eq_decLeast_iff]
  rfl

theorem decRdC_iff (m : ℕ) (a : Asg) (F : ℕ) : DecRdC O m a F ↔ decRd (O 7) m a = F :=
  (decFind_eq_iff _ _ _).symm

/-- **The coded decoded offer is the decoded offer**, on canonical paths. -/
theorem decEvC_iff {X : Set ℕ} (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) :
    ∀ μ b F, FunAsg ι b → (DecEvC O (mcode ι μ) b F ↔
      gcode ((decodeTables ι X).offer μ (pathOf ι b)) = F) := by
  intro μ b F _
  have hL : ∀ k ∈ decSel ι X μ, ∃ ν : Move I, mcode ι ν = k := fun k hk => by
    obtain ⟨ν, hν, -⟩ := decAdm_decSel ι X μ k hk
    exact ⟨ν, hν⟩
  rw [decodeTables_offer, decOffer, gcode_gdec, decPiece_pathOf ι hL, ← hO7]
  unfold DecEvC
  simp only [decSelC_iff ι hO5 hO6 hO7, decRdC_iff, exists_eq_left, hO7]

/-- **The row code of the decoded tables on codes.** -/
theorem rowCode_decode_iff {X : Set ℕ} (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (n : ℕ) :
    RowC DecEvC 6 O n ↔ n ∈ rowCode ι (decodeTables ι X) :=
  rowC_iff (decodeTables ι X) hO6 (decEvC_iff ι hO5 hO6 hO7) n

end Sem

end E1154.CTM
