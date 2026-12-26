import Mathlib
import E1154.CTM.TailCanon
import E1154.CTM.RowCodeGen
import E1154.CTM.CodedGame

/-!
# The canonical tables on codes (WP3b)

The canonical tables of `TailCanon` (`canonTables fcode D`) are read from natural-number data:
the order and the range of the coordinate codes, the reading entries and the activation levels.
This file gives the offer of the canonical tables on canonical paths (`RowCodeGen.pathOf`) as a
relation on codes, `CanonEvC O m b F`, arithmetical uniformly in the oracles
(`arith_canonEvC`) and equal to the offer when the oracles carry the data (`canonEvC_iff`). By
`RowCodeGen.rowC_iff` and `arith_rowC`, the row code of the canonical tables is then
arithmetical in these oracles (`rowCode_canon_iff`, `arith_rowCode_canon`): this is how the
tables built from the readings of the fused iteration are coded in a model.

On the canonical path `x = pathOf ι b` the option at the move `(η, l)` has code
`vOf b ⟪ι η, l⟫` (`fcode_pathOf`), so the branch node and the satisfaction of an entry are
primitive recursive in `b` and the entry, up to oracle lookups (`canonBranch`, `CanonSatC`). The
read family is `(allOpts k).filter P` with `P` arithmetical; it is given by its code `F₀`
(`CanonFamC`: `s ∈ fdec F₀` iff `fdec s` is an option of level `k` passing `P`), and the robust
defaults are a case split on the cardinality and the norm of `F₀` (`CanonRobC`), with the
codes `1` of `{∅}` and the code of `allOpts k` given by its members (`CanonAllC`).

Oracles: `5` the order of the coordinates (`⟪ι η, ι ξ⟫ ∈ O 5 ↔ η < ξ`), `6` the range of `ι`,
`8` the entries (`⟪⟪ι ξ, h⟫, encode e⟫` for `e ∈ D.ent ξ h`), `9` the activation levels
(`⟪ι ξ, l⟫ ∈ O 9 ↔ D.L ξ = l`). Oracle `6` is also the range oracle of `RowC`.

Search record (26 Dec 2026): WP3b's `TailCanon` (`CanonData`, `branchNode`, `Sat`, `unionVal`,
`famAt`, `mem_famAt`, `robust`, `readFam`, `canonTables_offer`) and `RowCodeGen` (`vOf`,
`pathOf`, `FunAsg`, `RowC`, `arith_rowC`, `rowC_iff`); WP5's `RowCode` (`mcode`), `FinCode`
(`fdec`, `fcode_fdec`, `fdec_fcode`, `fdec_injective`, `gdec_gcode`, `mem_words`,
`ArithOn.fmem`, `primrec_card'`, `primrec_pow2'`, `primrec_Nk'`, `primrec_Bk`), `CodedGame`
(`arith_wd'`), `Arith` (`ArithOn` combinators). Mathlib has no `Primrec.list_find?`, so the
lookup `vOf` is shown primitive recursive through a right fold (`vOf_eq_foldr`,
`primrec_vOf`); no existing file states it.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## Lookup in a piece and branch nodes -/

theorem vOf_eq_foldr (b : Asg) (k : ℕ) :
    vOf b k = b.foldr (fun p acc => if p.1 = k then p.2 else acc) 0 := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    unfold vOf at ih ⊢
    by_cases h : p.1 = k
    · simp [h]
    · simp [h, ih]

/-- The lookup in a piece is primitive recursive. -/
theorem primrec_vOf : Primrec₂ vOf := by
  have : Primrec fun q : Asg × ℕ => q.1.foldr (fun p acc => if p.1 = q.2 then p.2 else acc) 0 :=
    Primrec.list_foldr (h := fun q (z : (ℕ × ℕ) × ℕ) => if z.1.1 = q.2 then z.1.2 else z.2)
      Primrec.fst (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
  exact this.of_eq fun q => (vOf_eq_foldr q.1 q.2).symm

/-- The node of height `k` of the branch at the coordinate coded `c`, on the canonical path of
`b`. -/
def canonBranch (b : Asg) (c k : ℕ) : List ℕ := (List.range k).map fun l => vOf b (Nat.pair c l)

theorem primrec_canonBranch {α : Type*} [Primcodable α] {b : α → Asg} {c k : α → ℕ}
    (hb : Primrec b) (hc : Primrec c) (hk : Primrec k) :
    Primrec fun a => canonBranch (b a) (c a) (k a) :=
  Primrec.list_map (Primrec.list_range.comp hk)
    (primrec_vOf.comp (hb.comp Primrec.fst)
      (Primrec₂.natPair.comp (hc.comp Primrec.fst) Primrec.snd)).to₂

/-! ## The coded offer -/

/-- The canonical path of `b` satisfies the requirements of the entry `e` below the coordinate
coded `c` (oracle `5` the order, `6` the range of the coordinate codes). -/
def CanonSatC (O : Oracle) (b : Asg) (c : ℕ) (e : TEntry) : Prop :=
  ∀ r, r ∈ e.1 → r.1 ∈ O 6 ∧ Nat.pair r.1 c ∈ O 5 ∧
    ∀ l, l < r.2.length → r.2[l]? = some (vOf b (Nat.pair r.1 l))

/-- The option code `s` extends the branch node of height `k` at `c` inside the value of an
entry at height `k + 1` satisfied by the canonical path of `b` (oracle `8` the entries). -/
def CanonReadC (O : Oracle) (b : Asg) (c k s : ℕ) : Prop :=
  ∃ e : TEntry, Nat.pair (Nat.pair c (k + 1)) (encode e) ∈ O 8 ∧ CanonSatC O b c e ∧
    canonBranch b c k ++ [s] ∈ e.2

/-- `s` codes an option of level `k`. -/
def CanonOptC (k s : ℕ) : Prop := (∀ w, w ∈ fdec s → w < 2 ^ Nk k) ∧ (fdec s).card ≤ 2 ^ Bk k

/-- `F` codes the family read at the move `⟪c, k⟫` on the canonical path of `b`. -/
def CanonFamC (O : Oracle) (b : Asg) (c k F : ℕ) : Prop :=
  ∀ s, s ∈ fdec F ↔ CanonOptC k s ∧ CanonReadC O b c k s

/-- `F` codes the family of all options of level `k`. -/
def CanonAllC (k F : ℕ) : Prop := ∀ s, s ∈ fdec F ↔ CanonOptC k s

/-- `F` codes the robust offer at level `k`, activation level `L`, of the family coded `F₀`. -/
def CanonRobC (L k F₀ F : ℕ) : Prop :=
  (k < L ∧ ((fdec F₀).card = 1 ∧ F = F₀ ∨ ¬ (fdec F₀).card = 1 ∧ F = 1)) ∨
    (L ≤ k ∧ ∃ w, wd k (gdec F₀) = w ∧
      (2 ^ (Bk k / 2) ≤ w ∧ F = F₀ ∨ ¬ 2 ^ (Bk k / 2) ≤ w ∧ CanonAllC k F))

/-- **The canonical offer on codes**: the offer at the move coded `m` on the canonical path of
`b` has code `F` (oracle `9` the activation levels). -/
def CanonEvC (O : Oracle) (m : ℕ) (b : Asg) (F : ℕ) : Prop :=
  ∃ L, Nat.pair (Nat.unpair m).1 L ∈ O 9 ∧
    ∃ F₀, CanonFamC O b (Nat.unpair m).1 (Nat.unpair m).2 F₀ ∧
      CanonRobC L (Nat.unpair m).2 F₀ F

/-! ## Arithmeticity -/

section Arith

variable {α : Type*} [Primcodable α]

theorem arith_canonSatC {b : α → Asg} {c : α → ℕ} {e : α → TEntry} (hb : Primrec b)
    (hc : Primrec c) (he : Primrec e) : ArithOn fun O a => CanonSatC O (b a) (c a) (e a) := by
  unfold CanonSatC
  refine ArithOn.all (ArithOn.imp (ArithOn.listMem Primrec.snd
    (Primrec.fst.comp (he.comp Primrec.fst))) (ArithOn.and ?_ (ArithOn.and ?_ ?_)))
  · exact ArithOn.mem 6 (Primrec.fst.comp Primrec.snd)
  · exact ArithOn.mem 5 (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (hc.comp Primrec.fst))
  · refine ArithOn.all (ArithOn.imp (ArithOn.lt Primrec.snd (Primrec.list_length.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) ?_)
    exact ArithOn.eq (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd) (Primrec.option_some.comp (primrec_vOf.comp
        (hb.comp (Primrec.fst.comp Primrec.fst))
        (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))

theorem arith_canonReadC {b : α → Asg} {c k s : α → ℕ} (hb : Primrec b) (hc : Primrec c)
    (hk : Primrec k) (hs : Primrec s) :
    ArithOn fun O a => CanonReadC O (b a) (c a) (k a) (s a) := by
  unfold CanonReadC
  refine ArithOn.ex (ArithOn.and ?_ (ArithOn.and ?_ ?_))
  · exact ArithOn.mem 8 (Primrec₂.natPair.comp (Primrec₂.natPair.comp (hc.comp Primrec.fst)
      (Primrec.nat_add.comp (hk.comp Primrec.fst) (Primrec.const 1)))
      (Primrec.encode.comp Primrec.snd))
  · exact arith_canonSatC (hb.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd
  · exact ArithOn.listMem (Primrec.list_append.comp (primrec_canonBranch (hb.comp Primrec.fst)
      (hc.comp Primrec.fst) (hk.comp Primrec.fst))
      (Primrec.list_cons.comp (hs.comp Primrec.fst) (Primrec.const [])))
      (Primrec.snd.comp Primrec.snd)

theorem arith_canonOptC {k s : α → ℕ} (hk : Primrec k) (hs : Primrec s) :
    ArithOn fun _ a => CanonOptC (k a) (s a) := by
  unfold CanonOptC
  refine ArithOn.and (ArithOn.all (ArithOn.imp (ArithOn.fmem Primrec.snd (hs.comp Primrec.fst))
    (ArithOn.lt Primrec.snd (primrec_pow2' (primrec_Nk' (hk.comp Primrec.fst))))))
    (ArithOn.le (primrec_card' hs) (primrec_pow2' (primrec_Bk.comp hk)))

theorem arith_canonFamC {b : α → Asg} {c k F : α → ℕ} (hb : Primrec b) (hc : Primrec c)
    (hk : Primrec k) (hF : Primrec F) :
    ArithOn fun O a => CanonFamC O (b a) (c a) (k a) (F a) := by
  unfold CanonFamC
  refine ArithOn.all (ArithOn.iff (ArithOn.fmem Primrec.snd (hF.comp Primrec.fst))
    (ArithOn.and ?_ ?_))
  · exact arith_canonOptC (hk.comp Primrec.fst) Primrec.snd
  · exact arith_canonReadC (hb.comp Primrec.fst) (hc.comp Primrec.fst) (hk.comp Primrec.fst)
      Primrec.snd

theorem arith_canonAllC {k F : α → ℕ} (hk : Primrec k) (hF : Primrec F) :
    ArithOn fun _ a => CanonAllC (k a) (F a) := by
  unfold CanonAllC
  exact ArithOn.all (ArithOn.iff (ArithOn.fmem Primrec.snd (hF.comp Primrec.fst))
    (arith_canonOptC (hk.comp Primrec.fst) Primrec.snd))

theorem arith_canonRobC {L k F₀ F : α → ℕ} (hL : Primrec L) (hk : Primrec k) (hF₀ : Primrec F₀)
    (hF : Primrec F) : ArithOn fun _ a => CanonRobC (L a) (k a) (F₀ a) (F a) := by
  unfold CanonRobC
  have hc := ArithOn.eq (primrec_card' hF₀) (Primrec.const 1)
  refine ArithOn.or (ArithOn.and (ArithOn.lt hk hL) (ArithOn.or
    (ArithOn.and hc (ArithOn.eq hF hF₀)) (ArithOn.and hc.not (ArithOn.eq hF (Primrec.const 1)))))
    (ArithOn.and (ArithOn.le hL hk) (ArithOn.ex (ArithOn.and ?_ (ArithOn.or
      (ArithOn.and ?_ ?_) (ArithOn.and ?_ ?_)))))
  · exact arith_wd' (hk.comp Primrec.fst) (hF₀.comp Primrec.fst) Primrec.snd
  · exact ArithOn.le (primrec_pow2' (Primrec.nat_div.comp (primrec_Bk.comp (hk.comp Primrec.fst))
      (Primrec.const 2))) Primrec.snd
  · exact ArithOn.eq (hF.comp Primrec.fst) (hF₀.comp Primrec.fst)
  · exact (ArithOn.le (primrec_pow2' (Primrec.nat_div.comp (primrec_Bk.comp
      (hk.comp Primrec.fst)) (Primrec.const 2))) Primrec.snd).not
  · exact arith_canonAllC (hk.comp Primrec.fst) (hF.comp Primrec.fst)

end Arith

/-- **The coded canonical offer is arithmetical**, uniformly in the oracles. -/
theorem arith_canonEvC : ArithOn fun O (t : ℕ × Asg × ℕ) => CanonEvC O t.1 t.2.1 t.2.2 := by
  unfold CanonEvC
  have hm : Primrec fun p : ((ℕ × Asg × ℕ) × ℕ) × ℕ => Nat.unpair p.1.1.1 :=
    Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  refine ArithOn.ex (ArithOn.and ?_ (ArithOn.ex (ArithOn.and ?_ ?_)))
  · exact ArithOn.mem 9 (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
  · exact arith_canonFamC (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp hm) (Primrec.snd.comp hm) Primrec.snd
  · exact arith_canonRobC (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp hm) Primrec.snd
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))

/-! ## The coded offer is the offer -/

section Sem

variable {J : Type} [LinearOrder J]

omit [LinearOrder J] in
theorem fcode_pathOf (ι : J ↪ ℕ) (b : Asg) (η : J) (l : ℕ) :
    fcode (pathOf ι b (η, l)) = vOf b (Nat.pair (ι η) l) := by
  unfold pathOf
  rw [fcode_fdec]
  rfl

omit [LinearOrder J] in
theorem branchNode_pathOf (ι : J ↪ ℕ) (b : Asg) (ξ : J) (k : ℕ) :
    branchNode fcode (pathOf ι b) ξ k = canonBranch b (ι ξ) k := by
  unfold branchNode canonBranch
  simp only [fcode_pathOf]

/-- Codes of families by their members. -/
theorem fdec_iff_eq_gcode (n : ℕ) (G : Finset Opt) :
    (∀ s, s ∈ fdec n ↔ fdec s ∈ G) ↔ n = gcode G := by
  have key : ∀ s, s ∈ fdec (gcode G) ↔ fdec s ∈ G := by
    intro s
    rw [gcode, fdec_fcode, Finset.mem_image]
    constructor
    · rintro ⟨S, hS, rfl⟩
      rwa [fdec_fcode]
    · intro hs
      exact ⟨fdec s, hs, fcode_fdec s⟩
  constructor
  · intro h
    apply fdec_injective
    ext s
    rw [h, key]
  · rintro rfl
    exact key

theorem canonOptC_iff (k s : ℕ) : CanonOptC k s ↔ fdec s ∈ allOpts k := by
  unfold CanonOptC allOpts
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  simp only [mem_words]

theorem canonAllC_iff (k F : ℕ) : CanonAllC k F ↔ gcode (allOpts k) = F := by
  unfold CanonAllC
  rw [eq_comm, ← fdec_iff_eq_gcode]
  exact forall_congr' fun s => iff_congr Iff.rfl (canonOptC_iff k s)

/-- The robust case split on codes. -/
theorem canonRobC_iff (L k : ℕ) (G : Finset Opt) (F : ℕ) :
    CanonRobC L k (gcode G) F ↔ gcode (robust L k G) = F := by
  have hc : (fdec (gcode G)).card = G.card := by
    rw [gcode, fdec_fcode, Finset.card_image_of_injective _ fcode_injective]
  have h1 : gcode ({∅} : Finset Opt) = 1 := by simp [gcode, fcode]
  unfold CanonRobC robust
  rw [hc, gdec_gcode, canonAllC_iff]
  by_cases hkL : k < L
  · have hLk : ¬ L ≤ k := not_le.mpr hkL
    by_cases hG : G.card = 1
    · simp [hkL, hLk, hG, eq_comm]
    · simp [hkL, hLk, hG, h1, eq_comm]
  · have hLk : L ≤ k := not_lt.mp hkL
    by_cases hw : 2 ^ (Bk k / 2) ≤ wd k G
    · simp [hkL, hLk, hw, eq_comm]
    · simp [hkL, hLk, hw, eq_comm]

variable (D : CanonData J) {O : Oracle}

theorem canonSatC_iff (hO5 : ∀ η ξ, Nat.pair (D.ι η) (D.ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m) (b : Asg) (ξ : J) (e : TEntry) :
    CanonSatC O b (D.ι ξ) e ↔ Sat fcode D.ι ξ (pathOf D.ι b) e := by
  unfold CanonSatC Sat
  refine forall₂_congr fun r _ => ?_
  constructor
  · rintro ⟨h6, h5, hl⟩
    obtain ⟨η, hη⟩ := (hO6 _).mp h6
    refine ⟨η, hη, (hO5 η ξ).mp (by rw [hη]; exact h5), fun l hlt => ?_⟩
    have := hl l hlt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at this
    rw [fcode_pathOf, hη, this]
  · rintro ⟨η, hη, hlt, hl⟩
    refine ⟨(hO6 _).mpr ⟨η, hη⟩, by rw [← hη]; exact (hO5 η ξ).mpr hlt,
      fun l hl' => ?_⟩
    rw [List.getElem?_eq_getElem hl', ← hl l hl', fcode_pathOf, hη]

theorem mem_entryOracle_iff
    (hO8 : ∀ n, n ∈ O 8 ↔ ∃ (ξ : J) (h : ℕ) (e : TEntry),
      n = Nat.pair (Nat.pair (D.ι ξ) h) (encode e) ∧ e ∈ D.ent ξ h) (ξ : J) (h : ℕ) (e : TEntry) :
    Nat.pair (Nat.pair (D.ι ξ) h) (encode e) ∈ O 8 ↔ e ∈ D.ent ξ h := by
  rw [hO8]
  constructor
  · rintro ⟨ξ', h', e', heq, he'⟩
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp heq
    obtain ⟨h3, rfl⟩ := Nat.pair_eq_pair.mp h1
    obtain rfl := D.ι.injective h3
    obtain rfl := encode_injective h2
    exact he'
  · intro he
    exact ⟨ξ, h, e, rfl, he⟩

theorem canonReadC_iff (hO5 : ∀ η ξ, Nat.pair (D.ι η) (D.ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO8 : ∀ n, n ∈ O 8 ↔ ∃ (ξ : J) (h : ℕ) (e : TEntry),
      n = Nat.pair (Nat.pair (D.ι ξ) h) (encode e) ∧ e ∈ D.ent ξ h) (b : Asg) (ξ : J) (k s : ℕ) :
    CanonReadC O b (D.ι ξ) k s ↔ branchNode fcode (pathOf D.ι b) ξ k ++ [s] ∈
      unionVal (Sat fcode D.ι ξ (pathOf D.ι b)) (D.ent ξ (k + 1)) := by
  unfold CanonReadC unionVal
  rw [branchNode_pathOf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, h8, hs, hm⟩
    exact ⟨e, (mem_entryOracle_iff D hO8 ξ _ e).mp h8, (canonSatC_iff D hO5 hO6 b ξ e).mp hs,
      hm⟩
  · rintro ⟨e, he, hs, hm⟩
    exact ⟨e, (mem_entryOracle_iff D hO8 ξ _ e).mpr he,
      (canonSatC_iff D hO5 hO6 b ξ e).mpr hs, hm⟩

theorem canonFamC_iff (hO5 : ∀ η ξ, Nat.pair (D.ι η) (D.ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO8 : ∀ n, n ∈ O 8 ↔ ∃ (ξ : J) (h : ℕ) (e : TEntry),
      n = Nat.pair (Nat.pair (D.ι ξ) h) (encode e) ∧ e ∈ D.ent ξ h) (b : Asg) (ξ : J) (k F : ℕ) :
    CanonFamC O b (D.ι ξ) k F ↔ F = gcode (readFam fcode D ξ k (pathOf D.ι b)) := by
  rw [← fdec_iff_eq_gcode]
  unfold CanonFamC
  refine forall_congr' fun s => iff_congr Iff.rfl ?_
  rw [readFam, mem_famAt, fcode_fdec, canonOptC_iff, canonReadC_iff D hO5 hO6 hO8]

/-- **The coded canonical offer is the canonical offer**, on canonical paths. -/
theorem canonEvC_iff (hO5 : ∀ η ξ, Nat.pair (D.ι η) (D.ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO8 : ∀ n, n ∈ O 8 ↔ ∃ (ξ : J) (h : ℕ) (e : TEntry),
      n = Nat.pair (Nat.pair (D.ι ξ) h) (encode e) ∧ e ∈ D.ent ξ h)
    (hO9 : ∀ ξ l, Nat.pair (D.ι ξ) l ∈ O 9 ↔ D.L ξ = l) :
    ∀ μ b F, FunAsg D.ι b → (CanonEvC O (mcode D.ι μ) b F ↔
      gcode ((canonTables fcode D).offer μ (pathOf D.ι b)) = F) := by
  rintro ⟨ξ, k⟩ b F -
  rw [canonTables_offer]
  unfold CanonEvC
  simp only [mcode, Nat.unpair_pair, hO9, exists_eq_left', canonFamC_iff D hO5 hO6 hO8,
    exists_eq_left]
  exact canonRobC_iff _ _ _ _

/-- **The row code of the canonical tables on codes.** -/
theorem rowCode_canon_iff (hO5 : ∀ η ξ, Nat.pair (D.ι η) (D.ι ξ) ∈ O 5 ↔ η < ξ)
    (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO8 : ∀ n, n ∈ O 8 ↔ ∃ (ξ : J) (h : ℕ) (e : TEntry),
      n = Nat.pair (Nat.pair (D.ι ξ) h) (encode e) ∧ e ∈ D.ent ξ h)
    (hO9 : ∀ ξ l, Nat.pair (D.ι ξ) l ∈ O 9 ↔ D.L ξ = l) (n : ℕ) :
    RowC CanonEvC 6 O n ↔ n ∈ rowCode D.ι (canonTables fcode D) :=
  rowC_iff (canonTables fcode D) hO6 (canonEvC_iff D hO5 hO6 hO8 hO9) n

end Sem

/-- **The row code of the canonical tables is arithmetical** in the oracles. -/
theorem arith_rowCode_canon : ArithOn fun O n => RowC CanonEvC 6 O n :=
  arith_rowC arith_canonEvC 6

end E1154.CTM
