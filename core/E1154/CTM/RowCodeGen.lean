import Mathlib
import E1154.CTM.RowCode

/-!
# Row codes from evaluation on finite pieces (WP3b)

The row code of a table system (`RowCode.rowCode`) quantifies over all paths consistent with a
coded piece `a`. Since offers have finite bases, it is enough to evaluate the offer on the
canonical paths `pathOf ι b` of the pieces `b` extending `a` that are functional on move codes:
`pathOf ι b` takes the option coded in `b` at the assigned moves and `∅` elsewhere
(`mem_rowCode_iff_pathOf`, and `mem_digitCode_iff_pathOf` for readings). So the row code is arithmetical as
soon as the evaluation on canonical paths is (`arith_rowCode_of`, `arith_digitCode_of`): this
is how the canonical tables of `TailCanon` are seen to be coded in a model.

Search record (26 Dec 2026): WP5's `RowCode` (`rowCode`, `digitCode`, `Cons`, `restr`,
`cons_restr`, `mcode`), `FinCode` (`fdec`, `fcode`), `Arith` (`ArithOn`, `arith`). WP5's
`CodedClosure` describes row codes through essential coordinates instead; the evaluation form
here is new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

variable {I : Type} (ι : I ↪ ℕ)

/-- The value of the first pair of `b` with key `k`, or `0`. -/
def vOf (b : Asg) (k : ℕ) : ℕ := ((b.find? fun p => p.1 == k).map Prod.snd).getD 0

/-- The canonical path of a piece: the coded option at assigned moves, `∅` elsewhere. -/
def pathOf (b : Asg) : Path I := fun ν => fdec (vOf b (mcode ι ν))

/-- The code `k` is the code of a move. -/
def IsMoveCode (k : ℕ) : Prop := ∃ i, ι i = (Nat.unpair k).1

theorem isMoveCode_mcode (μ : Move I) : IsMoveCode ι (mcode ι μ) :=
  ⟨μ.1, by simp [mcode]⟩

theorem exists_mcode_of_isMoveCode {k : ℕ} (h : IsMoveCode ι k) : ∃ μ, mcode ι μ = k := by
  obtain ⟨i, hi⟩ := h
  exact ⟨(i, (Nat.unpair k).2), by simp [mcode, hi]⟩

/-- `b` is functional on the codes of moves. -/
def FunAsg (b : Asg) : Prop :=
  ∀ p ∈ b, ∀ q ∈ b, p.1 = q.1 → IsMoveCode ι p.1 → p.2 = q.2

theorem vOf_of_mem {b : Asg} (hb : FunAsg ι b) {k v : ℕ} (hk : IsMoveCode ι k)
    (h : (k, v) ∈ b) : vOf b k = v := by
  unfold vOf
  have hex : ∃ p ∈ b, (p.1 == k) = true := ⟨(k, v), h, by simp⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hp]
  have hpb := List.mem_of_find?_eq_some hp
  have hpk : p.1 = k := by simpa using List.find?_some hp
  simp only [Option.map_some, Option.getD_some]
  exact hb p hpb (k, v) h hpk (hpk ▸ hk)

theorem cons_pathOf {a b : Asg} (hab : ∀ p ∈ a, p ∈ b) (hb : FunAsg ι b) :
    Cons ι a (pathOf ι b) := by
  intro p hp μ hμ
  unfold pathOf
  rw [vOf_of_mem ι hb (hμ ▸ isMoveCode_mcode ι μ) (by rw [hμ]; exact hab p hp), fcode_fdec]

theorem funAsg_of_cons {a : Asg} {x : Path I} (hx : Cons ι a x) : FunAsg ι a := by
  intro p hp q hq hpq hk
  obtain ⟨μ, hμ⟩ := exists_mcode_of_isMoveCode ι hk
  rw [← hx p hp μ hμ, ← hx q hq μ (hμ.trans hpq)]

/-- The canonical path of `a ++ restr x l` agrees with `x` on `l`, if `x` is consistent with
`a`. -/
theorem pathOf_append_restr {a : Asg} {x : Path I} (hx : Cons ι a x) (l : List (Move I))
    {ν : Move I} (hν : ν ∈ l) : pathOf ι (a ++ restr ι x l) ν = x ν := by
  have hc : Cons ι (a ++ restr ι x l) x := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hx p hp
    · exact cons_restr ι x l p hp
  unfold pathOf
  rw [vOf_of_mem ι (funAsg_of_cons ι hc) (isMoveCode_mcode ι ν)
    (List.mem_append_right _ (List.mem_map.mpr ⟨ν, hν, rfl⟩)), fdec_fcode]

variable [LinearOrder I]

/-- **Row codes through canonical paths.** -/
theorem mem_rowCode_iff_pathOf (T : Tables I) (μ : Move I) (a : Asg) (F : ℕ) :
    Nat.pair (encode (mcode ι μ, a)) F ∈ rowCode ι T ↔
      ¬ FunAsg ι a ∨ ∀ b : Asg, (∀ p ∈ a, p ∈ b) → FunAsg ι b →
        gcode (T.offer μ (pathOf ι b)) = F := by
  constructor
  · rintro ⟨μ', a', F', he, hF⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp he
    obtain ⟨h2, rfl⟩ := Prod.ext_iff.mp (encode_injective h1)
    obtain rfl := mcode_injective ι h2
    by_cases ha : FunAsg ι a
    · exact Or.inr fun b hab hb => hF _ (cons_pathOf ι hab hb)
    · exact Or.inl ha
  · intro h
    refine ⟨μ, a, F, rfl, fun x hx => ?_⟩
    rcases h with h | h
    · exact absurd (funAsg_of_cons ι hx) h
    obtain ⟨S, -, hS⟩ := T.based μ
    have hc : Cons ι (a ++ restr ι x S.toList) x := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hx p hp
      · exact cons_restr ι x _ p hp
    rw [← h _ (fun p hp => List.mem_append_left _ hp) (funAsg_of_cons ι hc)]
    congr 1
    exact hS _ _ fun ν hν => (pathOf_append_restr ι hx _ (Finset.mem_toList.mpr hν)).symm

/-- **Digit codes through canonical paths.** -/
theorem mem_digitCode_iff_pathOf (R : Reading I) (j : ℕ) (a : Asg) (c : ℕ) :
    Nat.pair (encode (j, a)) c ∈ digitCode ι R ↔ (∃ d : Bool, encode d = c) ∧
      (¬ FunAsg ι a ∨ ∀ b : Asg, (∀ p ∈ a, p ∈ b) → FunAsg ι b →
        encode (R.digit j (pathOf ι b)) = c) := by
  constructor
  · rintro ⟨j', a', d, he, hd⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (encode_injective h1)
    refine ⟨⟨d, rfl⟩, ?_⟩
    by_cases ha : FunAsg ι a
    · exact Or.inr fun b hab hb => by rw [hd _ (cons_pathOf ι hab hb)]
    · exact Or.inl ha
  · rintro ⟨⟨d, rfl⟩, h⟩
    refine ⟨j, a, d, rfl, fun x hx => ?_⟩
    rcases h with h | h
    · exact absurd (funAsg_of_cons ι hx) h
    obtain ⟨S, hS⟩ := R.finite j
    have hc : Cons ι (a ++ restr ι x S.toList) x := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hx p hp
      · exact cons_restr ι x _ p hp
    have := h _ (fun p hp => List.mem_append_left _ hp) (funAsg_of_cons ι hc)
    rw [hS _ x fun ν hν => pathOf_append_restr ι hx _ (Finset.mem_toList.mpr hν)] at this
    exact encode_injective this

/-! ## The coded forms -/

/-- `b` is functional on the move codes, with oracle `r` the range of `ι`. -/
def FunAsgC (r : ℕ) (O : Oracle) (b : Asg) : Prop :=
  ∀ p, p ∈ b → ∀ q, q ∈ b → p.1 = q.1 → (Nat.unpair p.1).1 ∈ O r → p.2 = q.2

/-- The coded row code, from an evaluation relation `EvC O m b F` (the offer at the move coded
`m` on the canonical path of `b` has code `F`). -/
def RowC (EvC : Oracle → ℕ → Asg → ℕ → Prop) (r : ℕ) (O : Oracle) (n : ℕ) : Prop :=
  ∃ t : ℕ × Asg × ℕ, n = Nat.pair (encode (t.1, t.2.1)) t.2.2 ∧ (Nat.unpair t.1).1 ∈ O r ∧
    (¬ FunAsgC r O t.2.1 ∨
      ∀ b : Asg, (∀ p, p ∈ t.2.1 → p ∈ b) → FunAsgC r O b → EvC O t.1 b t.2.2)

/-- The coded digit code, from an evaluation relation `EvD O j b c` (digit `j` on the canonical
path of `b` has code `c`). -/
def DigitC (EvD : Oracle → ℕ → Asg → ℕ → Prop) (r : ℕ) (O : Oracle) (n : ℕ) : Prop :=
  ∃ t : ℕ × Asg × ℕ, n = Nat.pair (encode (t.1, t.2.1)) t.2.2 ∧ t.2.2 < 2 ∧
    (¬ FunAsgC r O t.2.1 ∨
      ∀ b : Asg, (∀ p, p ∈ t.2.1 → p ∈ b) → FunAsgC r O b → EvD O t.1 b t.2.2)

theorem arith_funAsgC (r : ℕ) : ArithOn fun O (b : Asg) => FunAsgC r O b := by
  unfold FunAsgC
  refine ArithOn.all (ArithOn.imp (ArithOn.listMem Primrec.snd Primrec.fst) (ArithOn.all ?_))
  refine ArithOn.imp (ArithOn.listMem Primrec.snd (Primrec.fst.comp Primrec.fst)) ?_
  refine ArithOn.imp (ArithOn.eq (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp Primrec.snd)) (ArithOn.imp ?_ ?_)
  · exact ArithOn.mem r (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  · exact ArithOn.eq (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)

/-- The common body of `RowC` and `DigitC`. -/
theorem arith_rowBody {EvC : Oracle → ℕ → Asg → ℕ → Prop}
    (h : ArithOn fun O (t : ℕ × Asg × ℕ) => EvC O t.1 t.2.1 t.2.2) (r : ℕ) :
    ArithOn fun O (p : ℕ × (ℕ × Asg × ℕ)) => ¬ FunAsgC r O p.2.2.1 ∨
      ∀ b : Asg, (∀ q, q ∈ p.2.2.1 → q ∈ b) → FunAsgC r O b → EvC O p.2.1 b p.2.2.2 := by
  have hf := arith_funAsgC r
  refine ArithOn.or (ArithOn.not (hf.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (ArithOn.all ?_)
  refine ArithOn.imp ?_ (ArithOn.imp (hf.comp Primrec.snd) ?_)
  · refine ArithOn.all (ArithOn.imp ?_ ?_)
    · exact ArithOn.listMem Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    · exact ArithOn.listMem Primrec.snd (Primrec.snd.comp Primrec.fst)
  · exact h.comp (f := fun q : (ℕ × (ℕ × Asg × ℕ)) × Asg => (q.1.2.1, q.2, q.1.2.2.2))
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair Primrec.snd
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))

theorem arith_rowC {EvC : Oracle → ℕ → Asg → ℕ → Prop}
    (h : ArithOn fun O (t : ℕ × Asg × ℕ) => EvC O t.1 t.2.1 t.2.2) (r : ℕ) :
    ArithOn fun O n => RowC EvC r O n := by
  unfold RowC
  refine ArithOn.ex (ArithOn.and ?_ (ArithOn.and ?_ (arith_rowBody h r)))
  · exact ArithOn.eq Primrec.fst (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · exact ArithOn.mem r (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))

theorem arith_digitC {EvD : Oracle → ℕ → Asg → ℕ → Prop}
    (h : ArithOn fun O (t : ℕ × Asg × ℕ) => EvD O t.1 t.2.1 t.2.2) (r : ℕ) :
    ArithOn fun O n => DigitC EvD r O n := by
  unfold DigitC
  refine ArithOn.ex (ArithOn.and ?_ (ArithOn.and ?_ (arith_rowBody h r)))
  · exact ArithOn.eq Primrec.fst (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · exact ArithOn.lt (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 2)

variable {ι}

omit [LinearOrder I] in
theorem funAsgC_iff {r : ℕ} {O : Oracle} (hr : ∀ m, m ∈ O r ↔ ∃ i, ι i = m) (b : Asg) :
    FunAsgC r O b ↔ FunAsg ι b := by
  unfold FunAsgC FunAsg IsMoveCode
  simp only [hr]

/-- **The coded row code is the row code.** -/
theorem rowC_iff {EvC : Oracle → ℕ → Asg → ℕ → Prop} {r : ℕ} {O : Oracle} (T : Tables I)
    (hr : ∀ m, m ∈ O r ↔ ∃ i, ι i = m)
    (hev : ∀ μ b F, FunAsg ι b → (EvC O (mcode ι μ) b F ↔ gcode (T.offer μ (pathOf ι b)) = F))
    (n : ℕ) : RowC EvC r O n ↔ n ∈ rowCode ι T := by
  constructor
  · rintro ⟨⟨m, a, F⟩, rfl, hm, h⟩
    obtain ⟨μ, rfl⟩ := exists_mcode_of_isMoveCode ι ((hr _).mp hm)
    refine (mem_rowCode_iff_pathOf ι T μ a F).mpr ?_
    rcases h with h | h
    · exact Or.inl fun h' => h ((funAsgC_iff hr a).mpr h')
    · exact Or.inr fun b hab hb =>
        (hev μ b F hb).mp (h b hab ((funAsgC_iff hr b).mpr hb))
  · intro hn
    obtain ⟨μ, a, F, rfl, -⟩ := id hn
    have h := (mem_rowCode_iff_pathOf ι T μ a F).mp hn
    refine ⟨⟨mcode ι μ, a, F⟩, rfl, (hr _).mpr ⟨μ.1, by simp [mcode]⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl fun h' => h ((funAsgC_iff hr a).mp h')
    · exact Or.inr fun b hab hb =>
        (hev μ b F ((funAsgC_iff hr b).mp hb)).mpr (h b hab ((funAsgC_iff hr b).mp hb))

/-- **The coded digit code is the digit code.** -/
theorem digitC_iff {EvD : Oracle → ℕ → Asg → ℕ → Prop} {r : ℕ} {O : Oracle} (R : Reading I)
    (hr : ∀ m, m ∈ O r ↔ ∃ i, ι i = m)
    (hev : ∀ j b c, FunAsg ι b → (EvD O j b c ↔ encode (R.digit j (pathOf ι b)) = c))
    (n : ℕ) : DigitC EvD r O n ↔ n ∈ digitCode ι R := by
  have hbool : ∀ c : ℕ, (∃ d : Bool, encode d = c) ↔ c < 2 := by
    intro c
    constructor
    · rintro ⟨d, rfl⟩; cases d <;> decide
    · intro hc
      interval_cases c
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  constructor
  · rintro ⟨⟨j, a, c⟩, rfl, hc, h⟩
    refine (mem_digitCode_iff_pathOf ι R j a c).mpr ⟨(hbool c).mpr hc, ?_⟩
    rcases h with h | h
    · exact Or.inl fun h' => h ((funAsgC_iff hr a).mpr h')
    · exact Or.inr fun b hab hb =>
        (hev j b c hb).mp (h b hab ((funAsgC_iff hr b).mpr hb))
  · intro hn
    obtain ⟨j, a, d, rfl, -⟩ := id hn
    obtain ⟨-, h⟩ := (mem_digitCode_iff_pathOf ι R j a (encode d)).mp hn
    refine ⟨⟨j, a, encode d⟩, rfl, (hbool _).mp ⟨d, rfl⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl fun h' => h ((funAsgC_iff hr a).mp h')
    · exact Or.inr fun b hab hb =>
        (hev j b _ ((funAsgC_iff hr b).mp hb)).mpr (h b hab ((funAsgC_iff hr b).mp hb))

end E1154.CTM
