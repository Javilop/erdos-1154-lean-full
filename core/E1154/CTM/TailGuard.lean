import Mathlib
import E1154.CTM.DecodeTables
import E1154.CTM.CodedGood
import E1154.CTM.TailRaw

/-!
# Legality, trees and the good-thinning guard on codes (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 and §6, proof of Proposition `tail`): the
generic tail path is the path whose branches are the generic branches of the trees; the dense
sets ask, for a candidate thinning `T'` coded in the stage model, that if `T'` is a good thinning
of the tail tables `T` and the path is legal for `T'` below a coordinate, then the tree read off
`T'` at that coordinate contains the generic branch (Lemma `thin` for tables,
`TailThin.coordTree_thin`). This file states the clauses of that guard arithmetically in a few
sets of naturals, so that the dense sets are definable over the stage model.

* **The path of a node oracle.** A set `Y` of naturals codes nodes `s : List ℕ` (lists of
  option codes) at coordinate codes `c` by `⟪c, encode s⟫ ∈ Y`. The value of the path at the
  level `k` of the coordinate code `c` is the `k`-th entry of the node of least code of length
  `k + 1` (`yNode`, `yv`, `pathOfY`): no choice is involved, and the graph of `yv` is
  arithmetical in `Y` (`arith_yv`). When the nodes of `Y` at `ι η` form a branch (one node of
  each length, closed under prefixes), the branch of `pathOfY ι Y` at `η` runs through them
  (`branchNode_pathOfY`).
* **Offers along histories, on codes.** The history `pathOfY ι Y` overwritten on the coordinate
  code `c` by a list `u` of option codes (`rowPathC`, an exact copy of `TailThin.rowPath`; its
  values on keys: `gdVal`) and the offer of the decoded tables `decodeTables ι X` along it
  (`GdOffC`, read through the decoder on codes `DecSelC`, `DecRdC` of `DecodeTables`;
  `gdOffC_iff`).
* **Legality** (`LegalAtC`, `LegalC`, `LegalBelowC`; `legalAtC_iff`, `legalC_iff`,
  `legalBelowC_iff`) and **the tree read off the tables** (`CoordC`, `coordC_iff`, with
  `coordTreeC`, an exact copy of `TailThin.coordTree`).
* **The good-thinning clause** (`GoodThinC`, `goodThinC_iff`): `X` is the row code of its
  decoded tables `T'` (`RowC DecEvC 6`), and `T'` thins the tail tables `T` of the raw oracles
  with loss `o(B_k)` (`CodedGood.ThinC`, `CodedGood.LossC`, with oracle `0` replaced by the
  arithmetical set `RawRowC` of `TailRaw`, `ArithOn.subst`).
* **The guard** (`GuardC`, `guardC_iff`): good thinning and legality below the coordinate give
  the node in the tree.
* Every clause is arithmetical uniformly in the oracles (`arith_yv`, `arith_legalAtC`,
  `arith_legalC`, `arith_legalBelowC`, `arith_coordC`, `arith_goodThinC`, `arith_guardC`), and
  for row codes of tables the decoded tables are the tables themselves (`legalC_iff_rowCode`,
  `legalBelowC_iff_rowCode`, `coordC_iff_rowCode`, `goodThinC_iff_rowCode`,
  `guardC_iff_rowCode`, by `decodeTables_rowCode`).

Oracles: `5` the order of the coordinates (`⟪ι η, ι ξ⟫ ∈ O 5 ↔ η < ξ`), `6` the range of `ι`,
`9` the activation heights, `11`, `12`, `13` the raw tree tables and frozen information (as in
`TailRaw.rawRowC_iff`), `7` the candidate row code `X`, `16` the node oracle `Y`; slot `0` is
used internally (the row code of the tail tables) and slot `8` inside `RawRowC`.

Search record (26 Dec 2026): WP3b's `DecodeTables` (`decLeast`, `eq_decLeast_iff`,
`decLeast_spec`, `decodeTables`, `decodeTables_rowCode`, `decSel`, `decAdm_decSel`, `decVal`,
`decVal_mcode`, `decPiece`, `DecSelC`, `DecRdC`, `decSelC_iff`, `decRdC_iff`, `DecEvC`,
`rowCode_decode_iff`, `arith_decSelC`, `arith_decRdC`, `arith_rowCode_decode`), `CodedGood`
(`ThinC`, `thinC_iff`, `arith_thinC`, `LossC`, `lossC_iff`, `arith_lossC`), `TailRaw`
(`rawNode`, `rawCanon`, `RawRowC`, `rawRowC_iff`, `arith_rawRowC`, `branchNode_eq_iff`),
`TailCanon` (`branchNode`, `canonTables`), `RowCode` (`mcode`, `rowCode`), `FinCode` (`fdec`,
`fcode`, `mem_gdec'`, `ArithOn.fmem`), `Arith` (`ArithOn`, `ArithOn.subst`); ctm's `TailThin`
(`rowPath`, `coordTree`, copied here as `rowPathC`, `coordTreeC`; ctm is not imported from core,
`TailGuardLink` proves the copies equal) and `TailSysComb` (`tailO`, `legal_of_branches`).
`CodedGood.LegalRowC` reads legality of finite coded rows; the legality of the infinite path of a
node oracle and the trees along it are new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## The path of a node oracle -/

/-- The node of least code at the coordinate code `c` with length `k + 1` (or `[]`). -/
noncomputable def yNode (Y : Set ℕ) (c k : ℕ) : List ℕ :=
  decLeast fun s => Nat.pair c (encode s) ∈ Y ∧ s.length = k + 1

/-- The value at the level `k` of the coordinate code `c`: the `k`-th entry of `yNode Y c k`,
or `0`. -/
noncomputable def yv (Y : Set ℕ) (c k : ℕ) : ℕ := (yNode Y c k).getD k 0

section Path

variable {I : Type} (ι : I ↪ ℕ)

/-- **The path of a node oracle.** -/
noncomputable def pathOfY (Y : Set ℕ) : Path I := fun μ => fdec (yv Y (ι μ.1) μ.2)

theorem fcode_pathOfY (Y : Set ℕ) (μ : Move I) : fcode (pathOfY ι Y μ) = yv Y (ι μ.1) μ.2 :=
  fcode_fdec _

/-- With one node of each length, the selected node is the node of that length. -/
theorem yNode_eq {Y : Set ℕ} {c : ℕ}
    (huniq : ∀ s t : List ℕ, Nat.pair c (encode s) ∈ Y → Nat.pair c (encode t) ∈ Y →
      s.length = t.length → s = t)
    {s : List ℕ} (hs : Nat.pair c (encode s) ∈ Y) {k : ℕ} (hk : s.length = k + 1) :
    yNode Y c k = s := by
  have h := decLeast_spec (P := fun s => Nat.pair c (encode s) ∈ Y ∧ s.length = k + 1)
    ⟨s, hs, hk⟩
  exact huniq _ _ h.1 hs (h.2.trans hk.symm)

/-- **The branch of the path of a node oracle.** If the nodes of `Y` at the coordinate code
`ι η` have one node of each length and are closed under prefixes, then the branch of
`pathOfY ι Y` at `η` passes through each of them. -/
theorem branchNode_pathOfY {Y : Set ℕ} {η : I}
    (huniq : ∀ s t : List ℕ, Nat.pair (ι η) (encode s) ∈ Y → Nat.pair (ι η) (encode t) ∈ Y →
      s.length = t.length → s = t)
    (hpre : ∀ s t : List ℕ, Nat.pair (ι η) (encode s) ∈ Y → t <+: s →
      Nat.pair (ι η) (encode t) ∈ Y)
    {s : List ℕ} (hs : Nat.pair (ι η) (encode s) ∈ Y) :
    branchNode fcode (pathOfY ι Y) η s.length = s := by
  rw [branchNode_eq_iff]
  intro l hl
  have hpre' := hpre s (s.take (l + 1)) hs (List.take_prefix _ _)
  have hlen : (s.take (l + 1)).length = l + 1 := by
    rw [List.length_take]; omega
  rw [fcode_pathOfY, yv, yNode_eq huniq hpre' hlen, List.getD_eq_getElem _ _ (by omega),
    List.getElem_take]

/-- The same, for the node of length `ℓ`. -/
theorem branchNode_pathOfY' {Y : Set ℕ} {η : I}
    (huniq : ∀ s t : List ℕ, Nat.pair (ι η) (encode s) ∈ Y → Nat.pair (ι η) (encode t) ∈ Y →
      s.length = t.length → s = t)
    (hpre : ∀ s t : List ℕ, Nat.pair (ι η) (encode s) ∈ Y → t <+: s →
      Nat.pair (ι η) (encode t) ∈ Y)
    {s : List ℕ} (hs : Nat.pair (ι η) (encode s) ∈ Y) {ℓ : ℕ} (hℓ : s.length = ℓ) :
    branchNode fcode (pathOfY ι Y) η ℓ = s := by
  subst hℓ
  exact branchNode_pathOfY ι huniq hpre hs

end Path

/-! ### The graph of `yv` -/

/-- Coded `s = yNode (O i) c k`. -/
def YNodeC (i : ℕ) (O : Oracle) (c k : ℕ) (s : List ℕ) : Prop :=
  ((Nat.pair c (encode s) ∈ O i ∧ s.length = k + 1) ∧
      ∀ s' : List ℕ, encode s' < encode s → ¬ (Nat.pair c (encode s') ∈ O i ∧
        s'.length = k + 1)) ∨
    (s = [] ∧ ∀ s' : List ℕ, ¬ (Nat.pair c (encode s') ∈ O i ∧ s'.length = k + 1))

theorem yNodeC_iff (i : ℕ) (O : Oracle) (c k : ℕ) (s : List ℕ) :
    YNodeC i O c k s ↔ s = yNode (O i) c k := by
  rw [yNode, eq_decLeast_iff]
  rfl

theorem yv_eq_iff (Y : Set ℕ) (c k v : ℕ) :
    yv Y c k = v ↔ ∃ s : List ℕ, s = yNode Y c k ∧ s.getD k 0 = v := by
  simp only [yv, exists_eq_left]

theorem arith_yNodeC (i : ℕ) :
    ArithOn fun O (p : (ℕ × ℕ) × List ℕ) => YNodeC i O p.1.1 p.1.2 p.2 := by
  unfold YNodeC
  have hP : ArithOn fun O (q : ((ℕ × ℕ) × List ℕ) × List ℕ) =>
      Nat.pair q.1.1.1 (encode q.2) ∈ O i ∧ q.2.length = q.1.1.2 + 1 :=
    ArithOn.and (ArithOn.mem i (Primrec₂.natPair.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.encode.comp Primrec.snd)))
      (ArithOn.eq (Primrec.list_length.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  refine ArithOn.or (ArithOn.and (ArithOn.and ?_ ?_) (ArithOn.all (ArithOn.imp ?_ hP.not)))
    (ArithOn.and (ArithOn.eq Primrec.snd (Primrec.const [])) (ArithOn.all hP.not))
  · exact ArithOn.mem i (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.encode.comp Primrec.snd))
  · exact ArithOn.eq (Primrec.list_length.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  · exact ArithOn.lt (Primrec.encode.comp Primrec.snd)
      (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))

/-- **The graph of `yv` is arithmetical** in the oracle `i` holding the node oracle. -/
theorem arith_yv (i : ℕ) : ArithOn fun O (p : ℕ × ℕ × ℕ) => yv (O i) p.1 p.2.1 = p.2.2 := by
  have h : ArithOn fun O (p : ℕ × ℕ × ℕ) =>
      ∃ s : List ℕ, YNodeC i O p.1 p.2.1 s ∧ s.getD p.2.1 0 = p.2.2 :=
    ArithOn.ex (ArithOn.and
      (arith_yNodeC i |>.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd))
      (ArithOn.eq ((Primrec.list_getD 0).comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact h.of_iff fun O p => by rw [yv_eq_iff]; simp only [yNodeC_iff]

theorem arith_yv' {α : Type*} [Primcodable α] (i : ℕ) {c k v : α → ℕ} (hc : Primrec c)
    (hk : Primrec k) (hv : Primrec v) : ArithOn fun O a => yv (O i) (c a) (k a) = v a :=
  (arith_yv i).comp (Primrec.pair hc (Primrec.pair hk hv))

/-! ## Histories overwritten on one coordinate -/

section Hist

variable {I : Type} [LinearOrder I]

/-- The history `y` with the options `s` on coordinate `i` (levels `< |s|`). An exact copy of
ctm's `Iterand.rowPath` (`TailThin`), which core does not import (`TailGuardLink`:
`rowPathC_eq`). -/
def rowPathC (y : Path I) (i : I) (s : List Opt) : Path I :=
  fun μ => if μ.1 = i then s.getD μ.2 (y μ) else y μ

/-- The tree at coordinate `i` read off from the tables `T` along the history `y`, as a tree of
codes of options. An exact copy of ctm's `Iterand.coordTree` (`TailThin`; `TailGuardLink`:
`coordTreeC_eq`). -/
def coordTreeC (enc : Finset ℕ → ℕ) (T : Tables I) (i : I) (y : Path I) : Set (List ℕ) :=
  {t | ∃ s : List Opt, t = s.map enc ∧
    ∀ k (h : k < s.length), s[k] ∈ T.offer (i, k) (rowPathC y i s)}

theorem rowPathC_nil (y : Path I) (i : I) : rowPathC y i [] = y := by
  funext μ
  unfold rowPathC
  split_ifs <;> rfl

end Hist

/-- The value at the key `k` of the history `pathOfY Y` overwritten on the coordinate code `c`
by the option codes `u`. -/
noncomputable def gdVal (Y : Set ℕ) (c : ℕ) (u : List ℕ) (k : ℕ) : ℕ :=
  if (Nat.unpair k).1 = c ∧ (Nat.unpair k).2 < u.length then u.getD (Nat.unpair k).2 0
  else yv Y (Nat.unpair k).1 (Nat.unpair k).2

theorem gdVal_mcode {I : Type} [LinearOrder I] (ι : I ↪ ℕ) (Y : Set ℕ) (η : I) (u : List ℕ)
    (ν : Move I) :
    gdVal Y (ι η) u (mcode ι ν) = fcode (rowPathC (pathOfY ι Y) η (u.map fdec) ν) := by
  unfold gdVal rowPathC
  simp only [mcode, Nat.unpair_pair, ι.injective.eq_iff]
  by_cases h1 : ν.1 = η
  · by_cases h2 : ν.2 < u.length
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, List.getD_eq_getElem u 0 h2,
        List.getD_eq_getElem (u.map fdec) _ (by rw [List.length_map]; exact h2),
        List.getElem_map, fcode_fdec]
    · rw [if_neg fun h => h2 h.2, if_pos h1,
        List.getD_eq_default (u.map fdec) _ (by rw [List.length_map]; omega), fcode_pathOfY]
  · rw [if_neg fun h => h1 h.1, if_neg h1, fcode_pathOfY]

/-! ## Offers along histories, on codes -/

/-- Coded `gdVal (O 16) c u k = v` (oracle `16` the node oracle). -/
def GdValC (O : Oracle) (c : ℕ) (u : List ℕ) (k v : ℕ) : Prop :=
  ((Nat.unpair k).1 = c ∧ (Nat.unpair k).2 < u.length ∧ v = u.getD (Nat.unpair k).2 0) ∨
    (¬ ((Nat.unpair k).1 = c ∧ (Nat.unpair k).2 < u.length) ∧
      yv (O 16) (Nat.unpair k).1 (Nat.unpair k).2 = v)

/-- `a` is the piece, on the list of codes `L`, of the history `pathOfY (O 16)` overwritten on
the coordinate code `c` by `u`. -/
def GdPieceC (O : Oracle) (c : ℕ) (u L : List ℕ) (a : Asg) : Prop :=
  a.map Prod.fst = L ∧ ∀ p, p ∈ a → GdValC O c u p.1 p.2

/-- **The offer along a history, on codes**: `w` is the code of an option offered at the
level `k` of the coordinate code `c` by the decoded tables of `O 7`, along the history
`pathOfY (O 16)` overwritten on `c` by `u` (oracles `5`, `6`, `7`, `16`). -/
def GdOffC (O : Oracle) (c : ℕ) (u : List ℕ) (k w : ℕ) : Prop :=
  ∃ L : List ℕ, ∃ a : Asg, ∃ F : ℕ, DecSelC O (Nat.pair c k) L ∧ GdPieceC O c u L a ∧
    DecRdC O (Nat.pair c k) a F ∧ w ∈ fdec F

theorem gdValC_iff (O : Oracle) (c : ℕ) (u : List ℕ) (k v : ℕ) :
    GdValC O c u k v ↔ gdVal (O 16) c u k = v := by
  unfold GdValC gdVal
  split_ifs with h
  · constructor
    · rintro (⟨-, -, rfl⟩ | ⟨h', -⟩)
      · rfl
      · exact absurd h h'
    · rintro rfl
      exact Or.inl ⟨h.1, h.2, rfl⟩
  · constructor
    · rintro (⟨h1, h2, -⟩ | ⟨-, h'⟩)
      · exact absurd ⟨h1, h2⟩ h
      · exact h'
    · intro h'
      exact Or.inr ⟨h, h'⟩

theorem gdPieceC_iff (O : Oracle) (c : ℕ) (u L : List ℕ) (a : Asg) :
    GdPieceC O c u L a ↔ a = L.map fun k => (k, gdVal (O 16) c u k) := by
  unfold GdPieceC
  constructor
  · rintro ⟨rfl, h⟩
    rw [List.map_map]
    conv_lhs => rw [← List.map_id a]
    refine List.map_congr_left fun p hp => ?_
    rw [id, Function.comp_apply, (gdValC_iff O c u p.1 p.2).mp (h p hp)]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp [List.map_map, Function.comp_def]
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      exact (gdValC_iff O c u k _).mpr rfl

section Sem

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ) {O : Oracle} {X Y : Set ℕ}

/-- **The offer along a history on codes is the offer of the decoded tables.** -/
theorem gdOffC_iff (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (hO16 : O 16 = Y) (η : I)
    (u : List ℕ) (k w : ℕ) :
    GdOffC O (ι η) u k w ↔
      fdec w ∈ (decodeTables ι X).offer (η, k) (rowPathC (pathOfY ι Y) η (u.map fdec)) := by
  set z := rowPathC (pathOfY ι Y) η (u.map fdec)
  have hpiece : (decSel ι X (η, k)).map (fun k' => (k', gdVal Y (ι η) u k')) =
      decPiece ι z (decSel ι X (η, k)) := by
    refine List.map_congr_left fun k' hk' => ?_
    obtain ⟨ν, rfl, -⟩ := decAdm_decSel ι X (η, k) k' hk'
    rw [decVal_mcode, gdVal_mcode]
  have hm : Nat.pair (ι η) k = mcode ι (η, k) := rfl
  rw [decodeTables_offer, decOffer, mem_gdec']
  unfold GdOffC
  simp only [hm, decSelC_iff ι hO5 hO6 hO7, gdPieceC_iff, hO16, decRdC_iff, hO7]
  constructor
  · rintro ⟨L, a, F, rfl, rfl, rfl, hw⟩
    rwa [hpiece] at hw
  · intro hw
    exact ⟨_, _, _, rfl, rfl, rfl, by rwa [hpiece]⟩

/-! ## Legality and trees on codes -/

/-- Coded legality at the level `k` of the coordinate code `c`: the value of the path of the
node oracle `O 16` there is offered by the decoded tables of `O 7`. -/
def LegalAtC (O : Oracle) (c k : ℕ) : Prop := ∃ v, yv (O 16) c k = v ∧ GdOffC O c [] k v

/-- **Legality at a move, on codes.** -/
theorem legalAtC_iff (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (hO16 : O 16 = Y) (η : I) (k : ℕ) :
    LegalAtC O (ι η) k ↔
      pathOfY ι Y (η, k) ∈ (decodeTables ι X).offer (η, k) (pathOfY ι Y) := by
  unfold LegalAtC
  rw [exists_eq_left', gdOffC_iff ι hO5 hO6 hO7 hO16, List.map_nil, rowPathC_nil, hO16]
  rfl

end Sem

/-- Coded legality of the path of the node oracle `O 16` for the decoded tables of `O 7`. -/
def LegalC (O : Oracle) : Prop := ∀ c k, c ∈ O 6 → LegalAtC O c k

/-- Coded legality at the coordinates below the coordinate code `c` (oracle `6` the coordinate
codes, `5` their order). -/
def LegalBelowC (O : Oracle) (c : ℕ) : Prop :=
  ∀ c' k, c' ∈ O 6 → Nat.pair c' c ∈ O 5 → LegalAtC O c' k

/-- **The tree read off the decoded tables of `O 7` at the coordinate code `c`, along the path
of `O 16`, on codes**: `t` codes a node all of whose entries are offered along the history
overwritten by the node itself. -/
def CoordC (O : Oracle) (c t : ℕ) : Prop :=
  ∃ u : List ℕ, encode u = t ∧ ∀ k, k < u.length → GdOffC O c u k (u.getD k 0)

section Sem2

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ) {O : Oracle} {X Y : Set ℕ}

/-- **Legality on codes.** -/
theorem legalC_iff (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (hO16 : O 16 = Y) :
    LegalC O ↔ (decodeTables ι X).Legal (pathOfY ι Y) := by
  unfold LegalC Tables.Legal Arena.Run
  constructor
  · intro h μ
    exact (legalAtC_iff ι hO5 hO6 hO7 hO16 μ.1 μ.2).mp (h _ _ ((hO6 _).mpr ⟨μ.1, rfl⟩))
  · intro h c k hc
    obtain ⟨η, rfl⟩ := (hO6 c).mp hc
    exact (legalAtC_iff ι hO5 hO6 hO7 hO16 η k).mpr (h (η, k))

/-- **Legality below a coordinate, on codes.** -/
theorem legalBelowC_iff (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (hO16 : O 16 = Y) (η : I) :
    LegalBelowC O (ι η) ↔ ∀ ν : Move I, ν.1 < η →
      pathOfY ι Y ν ∈ (decodeTables ι X).offer ν (pathOfY ι Y) := by
  unfold LegalBelowC
  constructor
  · intro h ν hν
    exact (legalAtC_iff ι hO5 hO6 hO7 hO16 ν.1 ν.2).mp
      (h _ _ ((hO6 _).mpr ⟨ν.1, rfl⟩) ((hO5 _ _).mpr hν))
  · intro h c' k hc' h5
    obtain ⟨η', rfl⟩ := (hO6 c').mp hc'
    exact (legalAtC_iff ι hO5 hO6 hO7 hO16 η' k).mpr (h (η', k) ((hO5 _ _).mp h5))

/-- **The tree read off the decoded tables, on codes.** -/
theorem coordC_iff (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = X) (hO16 : O 16 = Y) (η : I) (t : ℕ) :
    CoordC O (ι η) t ↔ rawNode t ∈ coordTreeC fcode (decodeTables ι X) η (pathOfY ι Y) := by
  have hu : ∀ u : List ℕ, encode u = t ↔ u = rawNode t := fun u =>
    ⟨fun h => by rw [← h, rawNode_encode], fun h => by rw [h, encode_rawNode]⟩
  unfold CoordC coordTreeC
  simp only [hu, exists_eq_left, Set.mem_ofPred_eq]
  set u := rawNode t
  constructor
  · intro h
    refine ⟨u.map fdec, ?_, fun k hk => ?_⟩
    · rw [List.map_map]
      conv_lhs => rw [← List.map_id u]
      exact List.map_congr_left fun n _ => (fcode_fdec n).symm
    · rw [List.length_map] at hk
      have := (gdOffC_iff ι hO5 hO6 hO7 hO16 η u k _).mp (h k hk)
      have e : (u.map fdec)[k] = fdec (u.getD k 0) := by
        rw [List.getElem_map, List.getD_eq_getElem _ _ hk]
      rw [e]
      exact this
  · rintro ⟨s, hs, h⟩ k hk
    have hsu : u.map fdec = s := by
      rw [hs, List.map_map]
      conv_rhs => rw [← List.map_id s]
      exact List.map_congr_left fun S _ => fdec_fcode S
    have hks : k < s.length := by rw [← hsu, List.length_map]; exact hk
    refine (gdOffC_iff ι hO5 hO6 hO7 hO16 η u k _).mpr ?_
    rw [hsu]
    have e : fdec (u.getD k 0) = s[k] := by
      rw [List.getD_eq_getElem _ _ hk]
      simp only [hs, List.getElem_map, fdec_fcode]
    rw [e]
    exact h k hks

end Sem2

/-! ## The good-thinning clause and the guard -/

/-- The oracles with slot `0` replaced by the row code of the tail tables of the raw oracles. -/
def guardO (O : Oracle) : Oracle := Function.update O 0 {n | RawRowC O n}

/-- **Good thinning on codes**: `O 7` is the row code of its decoded tables `T'`, and `T'` is a
thinning of the tail tables of the raw oracles with loss `o(B_k)`. -/
def GoodThinC (O : Oracle) : Prop :=
  (∀ n, n ∈ O 7 ↔ RowC DecEvC 6 O n) ∧ ThinC (guardO O) 0 ∧ LossC (guardO O) 0

/-- **The guard on codes**: at the coordinate code `p.1`, a good thinning along which the path
of `O 16` is legal below `p.1` keeps the node coded `p.2` in its tree. -/
def GuardC (O : Oracle) (p : ℕ × ℕ) : Prop :=
  (GoodThinC O ∧ LegalBelowC O p.1) → CoordC O p.1 p.2

section Good

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ) {O : Oracle} {X Y : Set ℕ}

/-- **Good thinning on codes.** -/
theorem goodThinC_iff (L : I → ℕ)
    (few : ∀ k, ∃ F : Finset I, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1)
    {Aent Aval Bfz : Set ℕ} (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite)
    (hO5 : ∀ η ξ, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ) (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO9 : ∀ ξ l, Nat.pair (ι ξ) l ∈ O 9 ↔ L ξ = l) (hO11 : O 11 = Aent) (hO12 : O 12 = Aval)
    (hO13 : O 13 = Bfz) (hO7 : O 7 = X) :
    GoodThinC O ↔ X = rowCode ι (decodeTables ι X) ∧
      Thinning (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) (decodeTables ι X) ∧
      ∃ ε, LittleO ε ∧
        LossBound (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) (decodeTables ι X) ε := by
  set T := canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)
  set T' := decodeTables ι X
  have e0 : guardO O 0 = rowCode ι T := by
    ext n
    rw [guardO, Function.update_self]
    exact rawRowC_iff ι L few hA hO5 hO6 hO9 hO11 hO12 hO13 n
  have e7 : guardO O 7 = O 7 := Function.update_of_ne (by decide) _ _
  have e6 : guardO O 6 = O 6 := Function.update_of_ne (by decide) _ _
  have hO6' : ∀ m, m ∈ guardO O 6 ↔ ∃ i, ι i = m := by rw [e6]; exact hO6
  have hrow : (∀ n, n ∈ O 7 ↔ RowC DecEvC 6 O n) ↔ X = rowCode ι T' := by
    rw [Set.ext_iff]
    simp only [rowCode_decode_iff ι hO5 hO6 hO7, hO7]
    exact Iff.rfl
  unfold GoodThinC
  rw [hrow]
  constructor
  · rintro ⟨hX, h2, h3⟩
    have e7' : guardO O 7 = rowCode ι T' := e7.trans (hO7.trans hX)
    exact ⟨hX, (thinC_iff ι T T' e0 e7').mp h2, (lossC_iff ι T T' e0 e7' hO6').mp h3⟩
  · rintro ⟨hX, h2, h3⟩
    have e7' : guardO O 7 = rowCode ι T' := e7.trans (hO7.trans hX)
    exact ⟨hX, (thinC_iff ι T T' e0 e7').mpr h2, (lossC_iff ι T T' e0 e7' hO6').mpr h3⟩

/-- **The guard on codes.** -/
theorem guardC_iff (L : I → ℕ)
    (few : ∀ k, ∃ F : Finset I, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1)
    {Aent Aval Bfz : Set ℕ} (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite)
    (hO5 : ∀ η ξ, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ) (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO9 : ∀ ξ l, Nat.pair (ι ξ) l ∈ O 9 ↔ L ξ = l) (hO11 : O 11 = Aent) (hO12 : O 12 = Aval)
    (hO13 : O 13 = Bfz) (hO7 : O 7 = X) (hO16 : O 16 = Y) (η : I) (t : ℕ) :
    GuardC O (ι η, t) ↔
      ((X = rowCode ι (decodeTables ι X) ∧
        Thinning (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) (decodeTables ι X) ∧
        ∃ ε, LittleO ε ∧ LossBound (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA))
          (decodeTables ι X) ε) ∧
        ∀ ν : Move I, ν.1 < η → pathOfY ι Y ν ∈ (decodeTables ι X).offer ν (pathOfY ι Y)) →
      rawNode t ∈ coordTreeC fcode (decodeTables ι X) η (pathOfY ι Y) := by
  unfold GuardC
  rw [goodThinC_iff ι L few hA hO5 hO6 hO9 hO11 hO12 hO13 hO7,
    legalBelowC_iff ι hO5 hO6 hO7 hO16, coordC_iff ι hO5 hO6 hO7 hO16]

end Good

/-! ## Row codes of given tables -/

section RowCodes

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ) {O : Oracle} {Y : Set ℕ}

/-- **Legality on codes, for the row code of given tables.** -/
theorem legalC_iff_rowCode (T'' : Tables I) (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = rowCode ι T'') (hO16 : O 16 = Y) :
    LegalC O ↔ T''.Legal (pathOfY ι Y) := by
  rw [legalC_iff ι hO5 hO6 hO7 hO16, decodeTables_rowCode]

/-- **Legality below a coordinate on codes, for the row code of given tables.** -/
theorem legalBelowC_iff_rowCode (T'' : Tables I)
    (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = rowCode ι T'') (hO16 : O 16 = Y) (η : I) :
    LegalBelowC O (ι η) ↔ ∀ ν : Move I, ν.1 < η → pathOfY ι Y ν ∈ T''.offer ν (pathOfY ι Y) := by
  rw [legalBelowC_iff ι hO5 hO6 hO7 hO16, decodeTables_rowCode]

/-- **The tree on codes, for the row code of given tables.** -/
theorem coordC_iff_rowCode (T'' : Tables I) (hO5 : ∀ η ξ : I, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (hO7 : O 7 = rowCode ι T'') (hO16 : O 16 = Y) (η : I)
    (t : ℕ) : CoordC O (ι η) t ↔ rawNode t ∈ coordTreeC fcode T'' η (pathOfY ι Y) := by
  rw [coordC_iff ι hO5 hO6 hO7 hO16, decodeTables_rowCode]

/-- **Good thinning on codes, for the row code of given tables.** -/
theorem goodThinC_iff_rowCode [WellFoundedLT I] (T'' : Tables I) (L : I → ℕ)
    (few : ∀ k, ∃ F : Finset I, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1)
    {Aent Aval Bfz : Set ℕ} (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite)
    (hO5 : ∀ η ξ, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ) (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO9 : ∀ ξ l, Nat.pair (ι ξ) l ∈ O 9 ↔ L ξ = l) (hO11 : O 11 = Aent) (hO12 : O 12 = Aval)
    (hO13 : O 13 = Bfz) (hO7 : O 7 = rowCode ι T'') :
    GoodThinC O ↔ Thinning (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) T'' ∧
      ∃ ε, LittleO ε ∧ LossBound (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) T'' ε := by
  rw [goodThinC_iff ι L few hA hO5 hO6 hO9 hO11 hO12 hO13 hO7, decodeTables_rowCode]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The guard on codes, for the row code of given tables.** -/
theorem guardC_iff_rowCode [WellFoundedLT I] (T'' : Tables I) (L : I → ℕ)
    (few : ∀ k, ∃ F : Finset I, (∀ i, L i ≤ k → i ∈ F) ∧ F.card ≤ k + 1)
    {Aent Aval Bfz : Set ℕ} (hA : ∀ c h, {n | Nat.pair (Nat.pair c h) n ∈ Aent}.Finite)
    (hO5 : ∀ η ξ, Nat.pair (ι η) (ι ξ) ∈ O 5 ↔ η < ξ) (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, ι ξ = m)
    (hO9 : ∀ ξ l, Nat.pair (ι ξ) l ∈ O 9 ↔ L ξ = l) (hO11 : O 11 = Aent) (hO12 : O 12 = Aval)
    (hO13 : O 13 = Bfz) (hO7 : O 7 = rowCode ι T'') (hO16 : O 16 = Y) (η : I) (t : ℕ) :
    GuardC O (ι η, t) ↔
      ((Thinning (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) T'' ∧
        ∃ ε, LittleO ε ∧ LossBound (canonTables fcode (rawCanon ι L few Aent Aval Bfz hA)) T'' ε) ∧
        ∀ ν : Move I, ν.1 < η → pathOfY ι Y ν ∈ T''.offer ν (pathOfY ι Y)) →
      rawNode t ∈ coordTreeC fcode T'' η (pathOfY ι Y) := by
  unfold GuardC
  rw [goodThinC_iff_rowCode ι T'' L few hA hO5 hO6 hO9 hO11 hO12 hO13 hO7,
    legalBelowC_iff_rowCode ι T'' hO5 hO6 hO7 hO16, coordC_iff_rowCode ι T'' hO5 hO6 hO7 hO16]

end RowCodes

/-! ## Arithmeticity -/

section Arith

variable {α : Type*} [Primcodable α]

theorem arith_gdValC {c : α → ℕ} {u : α → List ℕ} {k v : α → ℕ} (hc : Primrec c)
    (hu : Primrec u) (hk : Primrec k) (hv : Primrec v) :
    ArithOn fun O a => GdValC O (c a) (u a) (k a) (v a) := by
  unfold GdValC
  have h1 : Primrec fun a => (Nat.unpair (k a)).1 := Primrec.fst.comp (Primrec.unpair.comp hk)
  have h2 : Primrec fun a => (Nat.unpair (k a)).2 := Primrec.snd.comp (Primrec.unpair.comp hk)
  have hcond : ArithOn fun (_ : Oracle) a =>
      (Nat.unpair (k a)).1 = c a ∧ (Nat.unpair (k a)).2 < (u a).length :=
    ArithOn.and (ArithOn.eq h1 hc) (ArithOn.lt h2 (Primrec.list_length.comp hu))
  exact ArithOn.or (ArithOn.and (ArithOn.eq h1 hc) (ArithOn.and
      (ArithOn.lt h2 (Primrec.list_length.comp hu))
      (ArithOn.eq hv ((Primrec.list_getD 0).comp hu h2))))
    (ArithOn.and hcond.not (arith_yv' 16 h1 h2 hv))

theorem arith_gdPieceC {c : α → ℕ} {u L : α → List ℕ} {a : α → Asg} (hc : Primrec c)
    (hu : Primrec u) (hL : Primrec L) (ha : Primrec a) :
    ArithOn fun O x => GdPieceC O (c x) (u x) (L x) (a x) := by
  unfold GdPieceC
  exact ArithOn.and (ArithOn.eq (Primrec.list_map ha (Primrec.fst.comp Primrec.snd).to₂) hL)
    (ArithOn.all (ArithOn.imp (ArithOn.listMem Primrec.snd (ha.comp Primrec.fst))
      (arith_gdValC (hc.comp Primrec.fst) (hu.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

theorem arith_gdOffC {c : α → ℕ} {u : α → List ℕ} {k w : α → ℕ} (hc : Primrec c)
    (hu : Primrec u) (hk : Primrec k) (hw : Primrec w) :
    ArithOn fun O x => GdOffC O (c x) (u x) (k x) (w x) := by
  unfold GdOffC
  have hX : Primrec fun r : ((α × List ℕ) × Asg) × ℕ => r.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hL : Primrec fun r : ((α × List ℕ) × Asg) × ℕ => r.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec fun r : ((α × List ℕ) × Asg) × ℕ => r.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hm : Primrec fun r : ((α × List ℕ) × Asg) × ℕ => Nat.pair (c r.1.1.1) (k r.1.1.1) :=
    Primrec₂.natPair.comp (hc.comp hX) (hk.comp hX)
  refine ArithOn.ex (ArithOn.ex (ArithOn.ex ?_))
  exact ArithOn.and (arith_decSelC.comp (Primrec.pair hm hL))
    (ArithOn.and (arith_gdPieceC (hc.comp hX) (hu.comp hX) hL ha)
      (ArithOn.and (arith_decRdC hm ha Primrec.snd) (ArithOn.fmem (hw.comp hX) Primrec.snd)))

end Arith

/-- **Coded legality at a move is arithmetical.** -/
theorem arith_legalAtC : ArithOn fun O (p : ℕ × ℕ) => LegalAtC O p.1 p.2 := by
  unfold LegalAtC
  exact ArithOn.ex (ArithOn.and
    (arith_yv' 16 (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (arith_gdOffC (Primrec.fst.comp Primrec.fst) (Primrec.const [])
      (Primrec.snd.comp Primrec.fst) Primrec.snd))

/-- **Coded legality is arithmetical.** -/
theorem arith_legalC : ArithOn fun O (_ : ℕ) => LegalC O := by
  unfold LegalC
  exact ArithOn.all (ArithOn.all (ArithOn.imp
    (ArithOn.mem 6 (Primrec.snd.comp Primrec.fst))
    (arith_legalAtC.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))

/-- **Coded legality below a coordinate is arithmetical.** -/
theorem arith_legalBelowC : ArithOn fun O (c : ℕ) => LegalBelowC O c := by
  unfold LegalBelowC
  exact ArithOn.all (ArithOn.all (ArithOn.imp
    (ArithOn.mem 6 (Primrec.snd.comp Primrec.fst))
    (ArithOn.imp (ArithOn.mem 5 (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp Primrec.fst)))
      (arith_legalAtC.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))))

/-- **The coded tree is arithmetical.** -/
theorem arith_coordC : ArithOn fun O (p : ℕ × ℕ) => CoordC O p.1 p.2 := by
  unfold CoordC
  exact ArithOn.ex (ArithOn.and
    (ArithOn.eq (Primrec.encode.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
    (ArithOn.ball (Primrec.list_length.comp Primrec.snd)
      (arith_gdOffC (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst) Primrec.snd
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))

theorem arith_guardO (i : ℕ) : Arith fun O n => n ∈ guardO O i := by
  by_cases hi : i = 0
  · subst hi
    exact arith_rawRowC.toArith.congr fun O n => by simp [guardO]
  · exact (Arith.mem i Primrec.id).congr fun O n => by simp [guardO, hi]

/-- **Good thinning on codes is arithmetical.** -/
theorem arith_goodThinC : ArithOn fun O (_ : ℕ) => GoodThinC O := by
  unfold GoodThinC
  refine ArithOn.and ?_ (ArithOn.and ?_ ?_)
  · exact ArithOn.all (ArithOn.iff (ArithOn.mem 7 Primrec.snd)
      (arith_rowCode_decode.comp Primrec.snd))
  · exact (arith_thinC.subst guardO arith_guardO).comp (Primrec.const 0)
  · exact (arith_lossC.subst guardO arith_guardO).comp (Primrec.const 0)

/-- **The guard on codes is arithmetical.** -/
theorem arith_guardC : ArithOn fun O (p : ℕ × ℕ) => GuardC O p := by
  unfold GuardC
  exact ArithOn.imp (ArithOn.and (arith_goodThinC.comp (Primrec.const 0))
    (arith_legalBelowC.comp Primrec.fst)) arith_coordC

end E1154.CTM
