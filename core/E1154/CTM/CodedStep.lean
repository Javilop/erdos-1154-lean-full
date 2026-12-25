import E1154.CTM.CodedExc
import E1154.CTM.ArithSubst
import E1154.Process

/-!
# One step of the run on codes (WP5)

The state `s : St I` of the run is packed into one set of numbers, `stCode ι s`, with four
tagged parts (`⟪tag, m⟫`):
* tag `0`: the row code of the tables;
* tags `1`, `2`: the cuts of the coordinates of the parameters in the lists, at `⟪⟪ℓ, r⟫, d⟫`
  (`r`-th entry of the list of group `ℓ`, dyadic code `d`);
* tag `3`: the lengths of the lists, at `⟪ℓ, length⟫`.

The times of the successes are not stored: the run never reads them.

From the packed state `B 0`, the cuts of a parameter `y` (`B 2`, `B 3`) and the fixed oracles
(`B 1` digit code, `B 4` line graph, `B 5` order, `B 6` range), the oracles of the tests at a
group `ℓ` are `σS B ℓ` (`ArithOn.substP`). Then:
* `sucC_iff`: the success test `y ∉ Exc ∧ ¬ AvoidStart` at the state, on codes;
* `nextC_iff`: the packed code of the next state after a success at `y`;
* `arith_sucC`, `arith_nextC`: both are uniformly arithmetical.

Search record: core `Process.lean` (`St`, `Cond`, `newLst`, `step`, `run`) as it is; the coded
forms are new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## Packed codes -/

/-- Section of a set of codes. -/
def secS (X : Set ℕ) (i : ℕ) : Set ℕ := {n | Nat.pair i n ∈ X}

/-- Tagged union of a family of sets of codes. -/
def tagS (S : ℕ → Set ℕ) : Set ℕ := {n | (Nat.unpair n).2 ∈ S (Nat.unpair n).1}

@[simp] theorem pair_mem_tagS (S : ℕ → Set ℕ) (i n : ℕ) : Nat.pair i n ∈ tagS S ↔ n ∈ S i := by
  simp [tagS]

theorem secS_tagS (S : ℕ → Set ℕ) (i : ℕ) : secS (tagS S) i = S i := by
  ext n; simp [secS]

/-- The canonical dyadic cut of a real. -/
def cutSet (x : ℝ) : Set ℕ :=
  {d | dyv (Nat.unpair d).1 (Nat.unpair (Nat.unpair d).2).1 (Nat.unpair (Nat.unpair d).2).2 < x}

theorem isCutCode_cutSet (x : ℝ) : IsCutCode (cutSet x) x := by
  intro a b n; simp [cutSet]

/-- The parameter of the `r`-th entry of the list of group `ℓ` (`0` past the end). -/
def entry (L : ℕ → List ((ℝ × ℝ) × ℕ)) (ℓ r : ℕ) : ℝ × ℝ := ((L ℓ).getD r ((0, 0), 0)).1

/-- Cuts of coordinate `k` of the parameters of the lists. -/
def lcut (L : ℕ → List ((ℝ × ℝ) × ℕ)) (k : ℕ) : Set ℕ :=
  {n | (Nat.unpair n).2 ∈ cutSet (if k = 0 then (entry L (Nat.unpair (Nat.unpair n).1).1
    (Nat.unpair (Nat.unpair n).1).2).1 else (entry L (Nat.unpair (Nat.unpair n).1).1
    (Nat.unpair (Nat.unpair n).1).2).2)}

theorem pair_mem_lcut (L : ℕ → List ((ℝ × ℝ) × ℕ)) (k ℓ r d : ℕ) :
    Nat.pair (Nat.pair ℓ r) d ∈ lcut L k ↔
      d ∈ cutSet (if k = 0 then (entry L ℓ r).1 else (entry L ℓ r).2) := by
  simp [lcut]

/-- Lengths of the lists. -/
def llen (L : ℕ → List ((ℝ × ℝ) × ℕ)) : Set ℕ :=
  {n | (Nat.unpair n).2 = (L (Nat.unpair n).1).length}

theorem pair_mem_llen (L : ℕ → List ((ℝ × ℝ) × ℕ)) (ℓ m : ℕ) :
    Nat.pair ℓ m ∈ llen L ↔ m = (L ℓ).length := by
  simp [llen]

section Packed

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ)

/-- The parts of the packed state. -/
def stPart (s : Setup.St I) (k : ℕ) : Set ℕ :=
  if k = 0 then rowCode ι s.tab else if k = 1 then lcut s.lst 0 else if k = 2 then lcut s.lst 1
  else if k = 3 then llen s.lst else ∅

/-- **The packed code of a state.** -/
def stCode (s : Setup.St I) : Set ℕ := tagS (stPart ι s)

/-- The oracles of the tests at group `ℓ`, read from the packed state `B 0`. -/
def σS (B : Oracle) (ℓ : ℕ) : Oracle := fun i =>
  if i = 0 then secS (B 0) 0
  else if i = 7 then {m | Nat.pair 1 (Nat.pair (Nat.pair ℓ (Nat.unpair m).1) (Nat.unpair m).2) ∈ B 0}
  else if i = 8 then {m | Nat.pair 2 (Nat.pair (Nat.pair ℓ (Nat.unpair m).1) (Nat.unpair m).2) ∈ B 0}
  else B i

theorem σS_zero {B : Oracle} {s : Setup.St I} (hB : B 0 = stCode ι s) (ℓ : ℕ) :
    σS B ℓ 0 = rowCode ι s.tab := by
  simp [σS, hB, stCode, secS_tagS, stPart]

theorem σS_of {B : Oracle} (ℓ i : ℕ) (h0 : i ≠ 0) (h7 : i ≠ 7) (h8 : i ≠ 8) : σS B ℓ i = B i := by
  simp [σS, h0, h7, h8]

theorem sec_σS_seven {B : Oracle} {s : Setup.St I} (hB : B 0 = stCode ι s) (ℓ i : ℕ) :
    sec (σS B ℓ) 7 i = cutSet (entry s.lst ℓ i).1 := by
  ext d
  simp [sec, σS, hB, stCode, stPart, pair_mem_lcut]

theorem sec_σS_eight {B : Oracle} {s : Setup.St I} (hB : B 0 = stCode ι s) (ℓ i : ℕ) :
    sec (σS B ℓ) 8 i = cutSet (entry s.lst ℓ i).2 := by
  ext d
  simp [sec, σS, hB, stCode, stPart, pair_mem_lcut]

theorem len_mem {B : Oracle} {s : Setup.St I} (hB : B 0 = stCode ι s) (ℓ m : ℕ) :
    Nat.pair 3 (Nat.pair ℓ m) ∈ B 0 ↔ m = (s.lst ℓ).length := by
  simp [hB, stCode, stPart, pair_mem_llen]

end Packed

theorem mem_cutSet_of {S : Set ℕ} {x : ℝ} (hS : IsCutCode S x) (d : ℕ) : d ∈ S ↔ d ∈ cutSet x := by
  rw [← Nat.pair_unpair d, ← Nat.pair_unpair (Nat.unpair d).2, hS]
  simp [cutSet]

theorem mem_cutSet_zero (d : ℕ) : d ∈ cutSet 0 ↔ (Nat.unpair d).1 < (Nat.unpair (Nat.unpair d).2).1 := by
  simp only [cutSet, Set.mem_setOf_eq, dyv]
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.mpr (by positivity))
    · exact_mod_cast sub_neg.mp h
  · intro h
    exact Or.inr ⟨sub_neg.mpr (by exact_mod_cast h), by positivity⟩

theorem entry_newLst (L : ℕ → List ((ℝ × ℝ) × ℕ)) (ℓ ℓ' r : ℕ) (z : (ℝ × ℝ) × ℕ) :
    entry (Setup.newLst L ℓ z) ℓ' r = if ℓ' = ℓ then
      (if r < (L ℓ).length then entry L ℓ r else if r = (L ℓ).length then z.1 else 0)
      else if ℓ < ℓ' then 0 else entry L ℓ' r := by
  unfold entry Setup.newLst
  by_cases h : ℓ' = ℓ
  · subst h
    simp only [if_true]
    rcases lt_trichotomy r (L ℓ').length with hr | rfl | hr
    · rw [if_pos hr, List.getD_append _ _ _ _ hr]
    · rw [if_neg (lt_irrefl _), if_pos rfl, List.getD_append_right _ _ _ _ le_rfl]
      simp
    · rw [if_neg (by omega), if_neg (by omega), List.getD_append_right _ _ _ _ hr.le,
        List.getD_eq_default _ _ (by simp; omega)]
      rfl
  · simp only [if_neg h]
    by_cases h' : ℓ < ℓ'
    · simp [if_pos h']
    · simp [if_neg h']

section Oracles

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ)

/-- The success test at group `ℓ`, on codes. -/
def SucC (E : ExcData) (i₀ : ℕ) (B : Oracle) (ℓ : ℕ) : Prop :=
  ∃ m, Nat.pair 3 (Nat.pair ℓ m) ∈ B 0 ∧ ¬ excC E (σS B ℓ) ℓ m ∧
    ¬ ∃ L, StartC E.toHitData i₀ (σS B ℓ) ℓ L ∧
      (codedGame (leafT E.toHitData) (σS B ℓ)).win (ℓ, L, [])

/-- The oracles of the tests satisfy the hypotheses of the coded theorems. -/
structure OracleOK (P : Setup I) (s : Setup.St I) (y : ℝ × ℝ) (B : Oracle) : Prop where
  h0 : B 0 = stCode ι s
  h1 : B 1 = digitCode ι P.R
  h2 : IsCutCode (B 2) y.1
  h3 : IsCutCode (B 3) y.2
  h4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ B 4 ↔ ((ia : ℤ) - ib) ∈ P.c n
  h5 : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ B 5 ↔ i < i'
  h6 : ∀ m, m ∈ B 6 ↔ ∃ i, ι i = m

variable {ι}

theorem OracleOK.σ0 {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (h : OracleOK ι P s y B) (ℓ : ℕ) : σS B ℓ 0 = rowCode ι s.tab := σS_zero ι h.h0 ℓ

theorem OracleOK.σ1 {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (h : OracleOK ι P s y B) (ℓ : ℕ) : σS B ℓ 1 = digitCode ι P.R := by
  rw [σS_of ℓ 1 (by norm_num) (by norm_num) (by norm_num), h.h1]

theorem OracleOK.σ2 {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (h : OracleOK ι P s y B) (ℓ : ℕ) : IsCutCode (σS B ℓ 2) y.1 := by
  rw [σS_of ℓ 2 (by norm_num) (by norm_num) (by norm_num)]; exact h.h2

theorem OracleOK.σ3 {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (h : OracleOK ι P s y B) (ℓ : ℕ) : IsCutCode (σS B ℓ 3) y.2 := by
  rw [σS_of ℓ 3 (by norm_num) (by norm_num) (by norm_num)]; exact h.h3

theorem OracleOK.σ4 {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (h : OracleOK ι P s y B) (ℓ : ℕ) :
    ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ σS B ℓ 4 ↔ ((ia : ℤ) - ib) ∈ P.c n := by
  rw [σS_of ℓ 4 (by norm_num) (by norm_num) (by norm_num)]; exact h.h4

theorem OracleOK.σ5 {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (h : OracleOK ι P s y B) (ℓ : ℕ) : ∀ i i' : I, Nat.pair (ι i) (ι i') ∈ σS B ℓ 5 ↔ i < i' := by
  rw [σS_of ℓ 5 (by norm_num) (by norm_num) (by norm_num)]; exact h.h5

theorem OracleOK.σ6 {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (h : OracleOK ι P s y B) (ℓ : ℕ) : ∀ m, m ∈ σS B ℓ 6 ↔ ∃ i, ι i = m := by
  rw [σS_of ℓ 6 (by norm_num) (by norm_num) (by norm_num)]; exact h.h6

/-- The list parts of the next state (tag `k`, new cut from oracle `i`), at
`m = ⟪⟪ℓ', r⟫, d⟫`. -/
def ListC (B : Oracle) (k i ℓ m : ℕ) : Prop :=
  ((Nat.unpair (Nat.unpair m).1).1 < ℓ ∧ Nat.pair k m ∈ B 0) ∨
  ((Nat.unpair (Nat.unpair m).1).1 = ℓ ∧ ∃ len, Nat.pair 3 (Nat.pair ℓ len) ∈ B 0 ∧
    (((Nat.unpair (Nat.unpair m).1).2 < len ∧ Nat.pair k m ∈ B 0) ∨
     ((Nat.unpair (Nat.unpair m).1).2 = len ∧ (Nat.unpair m).2 ∈ B i) ∨
     (len < (Nat.unpair (Nat.unpair m).1).2 ∧
       (Nat.unpair (Nat.unpair m).2).1 < (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).1))) ∨
  (ℓ < (Nat.unpair (Nat.unpair m).1).1 ∧
    (Nat.unpair (Nat.unpair m).2).1 < (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).1)

/-- The length part of the next state, at `m = ⟪ℓ', v⟫`. -/
def LenC (B : Oracle) (ℓ m : ℕ) : Prop :=
  ((Nat.unpair m).1 < ℓ ∧ Nat.pair 3 m ∈ B 0) ∨
  ((Nat.unpair m).1 = ℓ ∧ ∃ len, Nat.pair 3 (Nat.pair ℓ len) ∈ B 0 ∧ (Nat.unpair m).2 = len + 1) ∨
  (ℓ < (Nat.unpair m).1 ∧ (Nat.unpair m).2 = 0)

/-- **The packed code of the next state** after a success at group `ℓ`. -/
def NextC (D : HitData) (i₀ : ℕ) (B : Oracle) (ℓ n : ℕ) : Prop :=
  ((Nat.unpair n).1 = 0 ∧ ThinRowC D i₀ (σS B ℓ) ℓ (Nat.unpair n).2) ∨
  ((Nat.unpair n).1 = 1 ∧ ListC B 1 2 ℓ (Nat.unpair n).2) ∨
  ((Nat.unpair n).1 = 2 ∧ ListC B 2 3 ℓ (Nat.unpair n).2) ∨
  ((Nat.unpair n).1 = 3 ∧ LenC B ℓ (Nat.unpair n).2)

theorem listC_iff {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (hB : OracleOK ι P s y B) (ℓ : ℕ) (z : (ℝ × ℝ) × ℕ) (hz : z.1 = y) (k : ℕ) (hk : k = 0 ∨ k = 1)
    (m : ℕ) : ListC B (k + 1) (k + 2) ℓ m ↔ m ∈ lcut (Setup.newLst s.lst ℓ z) k := by
  have hcut : ∀ d, d ∈ B (k + 2) ↔ d ∈ cutSet (if k = 0 then y.1 else y.2) := by
    intro d
    rcases hk with rfl | rfl
    · exact mem_cutSet_of hB.h2 d
    · exact mem_cutSet_of hB.h3 d
  have hold : ∀ ℓ' r d, Nat.pair (k + 1) (Nat.pair (Nat.pair ℓ' r) d) ∈ B 0 ↔
      d ∈ cutSet (if k = 0 then (entry s.lst ℓ' r).1 else (entry s.lst ℓ' r).2) := by
    intro ℓ' r d
    rw [hB.h0, stCode, pair_mem_tagS, ← pair_mem_lcut]
    rcases hk with rfl | rfl <;> simp [stPart]
  rw [← Nat.pair_unpair m, ← Nat.pair_unpair (Nat.unpair m).1]
  set ℓ' := (Nat.unpair (Nat.unpair m).1).1
  set r := (Nat.unpair (Nat.unpair m).1).2
  set d := (Nat.unpair m).2
  simp only [ListC, Nat.unpair_pair, pair_mem_lcut, entry_newLst, hold, hcut, len_mem ι hB.h0,
    exists_eq_left]
  rcases lt_trichotomy ℓ' ℓ with h | rfl | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp only [lt_irrefl, false_and, true_and, false_or, or_false, if_true]
    rcases lt_trichotomy r (s.lst ℓ').length with hr | hr | hr
    · simp [hr, hr.ne, not_lt.mpr hr.le]
    · simp [hr, hz]
    · simp only [hr, true_and, hr.ne', not_lt.mpr hr.le, false_and, false_or, if_false]
      rcases hk with rfl | rfl <;> simp [mem_cutSet_zero]
  · simp only [h, true_and, h.ne', not_lt.mpr h.le, false_and, false_or, if_false, if_true]
    rcases hk with rfl | rfl <;> simp [mem_cutSet_zero]

theorem lenC_iff {P : Setup I} {s : Setup.St I} {y : ℝ × ℝ} {B : Oracle}
    (hB : OracleOK ι P s y B) (ℓ : ℕ) (z : (ℝ × ℝ) × ℕ) (m : ℕ) :
    LenC B ℓ m ↔ m ∈ llen (Setup.newLst s.lst ℓ z) := by
  have hold : ∀ ℓ' v, Nat.pair 3 (Nat.pair ℓ' v) ∈ B 0 ↔ v = (s.lst ℓ').length :=
    fun ℓ' v => len_mem ι hB.h0 ℓ' v
  rw [← Nat.pair_unpair m]
  set ℓ' := (Nat.unpair m).1
  set v := (Nat.unpair m).2
  simp only [LenC, Nat.unpair_pair, pair_mem_llen, hold, exists_eq_left, Setup.newLst]
  rcases lt_trichotomy ℓ' ℓ with h | rfl | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp
  · simp [h, h.ne', not_lt.mpr h.le]

end Oracles

section Step

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {ι : I ↪ ℕ}

/-- **The success test on codes.** -/
theorem sucC_iff (P : Setup I) {E : ExcData} (hE : E.Agrees P) {s : Setup.St I} {y : ℝ × ℝ}
    {B : Oracle} (hB : OracleOK ι P s y B) (ℓ : ℕ) :
    SucC E (ι P.i₀) B ℓ ↔ y ∉ P.Exc ℓ ((s.lst ℓ).map Prod.fst) ∧ ¬ P.AvoidStart s.tab ℓ y := by
  have hL : ∀ i < ((s.lst ℓ).map Prod.fst).length,
      IsCutCode (sec (σS B ℓ) 7 i) (((s.lst ℓ).map Prod.fst).getD i 0).1 ∧
      IsCutCode (sec (σS B ℓ) 8 i) (((s.lst ℓ).map Prod.fst).getD i 0).2 := by
    intro i hi
    rw [sec_σS_seven ι hB.h0, sec_σS_eight ι hB.h0]
    have e : ((s.lst ℓ).map Prod.fst).getD i 0 = entry s.lst ℓ i := by
      rw [List.getD_eq_getElem _ _ hi, entry, List.getD_eq_getElem _ _ (by simpa using hi),
        List.getElem_map]
    rw [e]
    exact ⟨isCutCode_cutSet _, isCutCode_cutSet _⟩
  have hx := excC_iff P hE (hB.σ4 ℓ) _ hL (hB.σ2 ℓ) (hB.σ3 ℓ) ℓ
  rw [List.length_map] at hx
  unfold SucC
  rw [avoidStart_iff_coded ι P hE.hit s.tab ℓ y (hB.σ0 ℓ) (hB.σ1 ℓ) (hB.σ2 ℓ) (hB.σ3 ℓ)
    (hB.σ4 ℓ) (hB.σ5 ℓ)]
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    rw [len_mem ι hB.h0] at hm
    subst hm
    exact ⟨fun h => h1 (hx.mpr h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, (len_mem ι hB.h0 ℓ _).mpr rfl, fun h => h1 (hx.mp h), h2⟩

/-- **The packed code of the next state.** -/
theorem nextC_iff (P : Setup I) {E : ExcData} (hE : E.Agrees P) {s : Setup.St I} {y : ℝ × ℝ}
    {B : Oracle} (hB : OracleOK ι P s y B) (ℓ t n : ℕ) :
    NextC E.toHitData (ι P.i₀) B ℓ n ↔
      n ∈ stCode ι ⟨P.thin s.tab ℓ y, Setup.newLst s.lst ℓ (y, t)⟩ := by
  rw [← Nat.pair_unpair n]
  set k := (Nat.unpair n).1
  set m := (Nat.unpair n).2
  simp only [NextC, Nat.unpair_pair, stCode, pair_mem_tagS, stPart]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · simp only [true_and, if_true, zero_ne_one, false_and, or_false, OfNat.zero_ne_ofNat]
      exact (thinRowC_iff ι P hE.hit s.tab ℓ y (hB.σ0 ℓ) (hB.σ1 ℓ) (hB.σ2 ℓ) (hB.σ3 ℓ)
        (hB.σ4 ℓ) (hB.σ5 ℓ) (hB.σ6 ℓ) m).symm
    · simp only [one_ne_zero, false_and, true_and, false_or, if_true, if_false, OfNat.one_ne_ofNat,
        or_false]
      exact listC_iff hB ℓ (y, t) rfl 0 (Or.inl rfl) m
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, true_and, false_or, if_true,
        if_false, or_false, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff]
      exact listC_iff hB ℓ (y, t) rfl 1 (Or.inr rfl) m
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, true_and, false_or, if_true,
        if_false, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff]
      exact lenC_iff hB ℓ (y, t) m
  · simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      false_and, or_self, if_false, Set.mem_empty_iff_false]

end Step

/-! ## The initial state -/

/-- The packed code of the initial state, from the row code `O 0` of the tables. -/
def InitC (O : Oracle) (n : ℕ) : Prop :=
  ((Nat.unpair n).1 = 0 ∧ (Nat.unpair n).2 ∈ O 0) ∨
  (((Nat.unpair n).1 = 1 ∨ (Nat.unpair n).1 = 2) ∧
    (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1 <
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2).1) ∨
  ((Nat.unpair n).1 = 3 ∧ (Nat.unpair (Nat.unpair n).2).2 = 0)

theorem initC_iff {I : Type} [LinearOrder I] (ι : I ↪ ℕ) (T : Tables I) {O : Oracle}
    (hO : O 0 = rowCode ι T) (n : ℕ) :
    InitC O n ↔ n ∈ stCode ι (⟨T, fun _ => []⟩ : Setup.St I) := by
  have hz : ∀ ℓ r, entry (fun _ => ([] : List ((ℝ × ℝ) × ℕ))) ℓ r = 0 := fun _ _ => rfl
  rw [← Nat.pair_unpair n]
  set k := (Nat.unpair n).1
  set m := (Nat.unpair n).2
  simp only [InitC, Nat.unpair_pair, stCode, pair_mem_tagS, stPart, hO]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · simp
    · simp [lcut, hz, mem_cutSet_zero]
    · simp [lcut, hz, mem_cutSet_zero]
    · simp [llen]
  · simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      false_and, or_self, if_false, Set.mem_empty_iff_false]

theorem arith_initC : ArithOn fun O (n : ℕ) => InitC O n := by
  have hu : Primrec fun n : ℕ => Nat.unpair n := Primrec.unpair
  have p1 : Primrec fun n : ℕ => (Nat.unpair n).1 := Primrec.fst.comp hu
  have p2 : Primrec fun n : ℕ => (Nat.unpair n).2 := Primrec.snd.comp hu
  have pD : Primrec fun n : ℕ => (Nat.unpair (Nat.unpair n).2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp p2)
  have pN1 : Primrec fun n : ℕ => (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp pD)
  have pN2 : Primrec fun n : ℕ => (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp pD)))
  unfold InitC
  exact ArithOn.or (ArithOn.and (ArithOn.eq p1 (Primrec.const 0)) (ArithOn.mem 0 p2))
    (ArithOn.or (ArithOn.and (ArithOn.or (ArithOn.eq p1 (Primrec.const 1))
      (ArithOn.eq p1 (Primrec.const 2))) (ArithOn.lt pN1 pN2))
    (ArithOn.and (ArithOn.eq p1 (Primrec.const 3)) (ArithOn.eq pD (Primrec.const 0))))

/-! ## Arithmeticity -/

theorem mem_σS_zero (B : Oracle) (ℓ n : ℕ) : n ∈ σS B ℓ 0 ↔ Nat.pair 0 n ∈ B 0 := by
  simp [σS, secS]

theorem mem_σS_seven (B : Oracle) (ℓ n : ℕ) : n ∈ σS B ℓ 7 ↔
    Nat.pair 1 (Nat.pair (Nat.pair ℓ (Nat.unpair n).1) (Nat.unpair n).2) ∈ B 0 := by
  simp [σS]

theorem mem_σS_eight (B : Oracle) (ℓ n : ℕ) : n ∈ σS B ℓ 8 ↔
    Nat.pair 2 (Nat.pair (Nat.pair ℓ (Nat.unpair n).1) (Nat.unpair n).2) ∈ B 0 := by
  simp [σS]

theorem primrec_tagKey (k : ℕ) : Primrec fun p : ℕ × ℕ =>
    Nat.pair k (Nat.pair (Nat.pair p.1 (Nat.unpair p.2).1) (Nat.unpair p.2).2) :=
  Primrec₂.natPair.comp (Primrec.const k) (Primrec₂.natPair.comp (Primrec₂.natPair.comp
    Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

theorem arith_σS (i : ℕ) : ArithOn fun B (p : ℕ × ℕ) => p.2 ∈ σS B p.1 i := by
  by_cases h0 : i = 0
  · subst h0
    exact (ArithOn.mem 0 (f := fun p : ℕ × ℕ => Nat.pair 0 p.2)
      (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd)).of_iff
      fun B p => (mem_σS_zero B p.1 p.2).symm
  by_cases h7 : i = 7
  · subst h7
    exact (ArithOn.mem 0 (primrec_tagKey 1)).of_iff fun B p => (mem_σS_seven B p.1 p.2).symm
  by_cases h8 : i = 8
  · subst h8
    exact (ArithOn.mem 0 (primrec_tagKey 2)).of_iff fun B p => (mem_σS_eight B p.1 p.2).symm
  exact (ArithOn.mem i Primrec.snd).of_iff fun B p => by rw [σS_of p.1 i h0 h7 h8]

theorem arith_listC (k i : ℕ) : ArithOn fun B (p : ℕ × ℕ) => ListC B k i p.1 p.2 := by
  have hu : Primrec fun p : ℕ × ℕ => Nat.unpair p.2 := Primrec.unpair.comp Primrec.snd
  have pL : Primrec fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.2).1).1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp hu))
  have pR : Primrec fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.2).1).2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp hu))
  have pD : Primrec fun p : ℕ × ℕ => (Nat.unpair p.2).2 := Primrec.snd.comp hu
  have pN1 : Primrec fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.2).2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp pD)
  have pN2 : Primrec fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp pD)))
  have hmem : ArithOn fun B (p : ℕ × ℕ) => Nat.pair k p.2 ∈ B 0 :=
    ArithOn.mem 0 (Primrec₂.natPair.comp (Primrec.const k) Primrec.snd)
  have hneg : ArithOn fun _ (p : ℕ × ℕ) =>
      (Nat.unpair (Nat.unpair p.2).2).1 < (Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2).1 :=
    ArithOn.lt pN1 pN2
  unfold ListC
  exact ArithOn.or (ArithOn.and (ArithOn.lt pL Primrec.fst) hmem) (ArithOn.or (ArithOn.and
    (ArithOn.eq pL Primrec.fst) (ArithOn.ex (ArithOn.and (ArithOn.mem 0 (Primrec₂.natPair.comp
      (Primrec.const 3) (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
      (ArithOn.or (ArithOn.and (ArithOn.lt (pR.comp Primrec.fst) Primrec.snd)
        (hmem.comp Primrec.fst)) (ArithOn.or (ArithOn.and (ArithOn.eq (pR.comp Primrec.fst)
        Primrec.snd) (ArithOn.mem i (pD.comp Primrec.fst))) (ArithOn.and
        (ArithOn.lt Primrec.snd (pR.comp Primrec.fst)) (hneg.comp Primrec.fst)))))))
    (ArithOn.and (ArithOn.lt Primrec.fst pL) hneg))

theorem arith_lenC : ArithOn fun B (p : ℕ × ℕ) => LenC B p.1 p.2 := by
  have hu : Primrec fun p : ℕ × ℕ => Nat.unpair p.2 := Primrec.unpair.comp Primrec.snd
  have p1 : Primrec fun p : ℕ × ℕ => (Nat.unpair p.2).1 := Primrec.fst.comp hu
  have p2 : Primrec fun p : ℕ × ℕ => (Nat.unpair p.2).2 := Primrec.snd.comp hu
  unfold LenC
  exact ArithOn.or (ArithOn.and (ArithOn.lt p1 Primrec.fst) (ArithOn.mem 0
    (Primrec₂.natPair.comp (Primrec.const 3) Primrec.snd))) (ArithOn.or (ArithOn.and
    (ArithOn.eq p1 Primrec.fst) (ArithOn.ex (ArithOn.and (ArithOn.mem 0 (Primrec₂.natPair.comp
      (Primrec.const 3) (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
      (ArithOn.eq (p2.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))))
    (ArithOn.and (ArithOn.lt Primrec.fst p1) (ArithOn.eq p2 (Primrec.const 0))))

theorem arith_sucC {E : ExcData} (hE : E.Prim) (i₀ : ℕ) :
    ArithOn fun B (ℓ : ℕ) => SucC E i₀ B ℓ := by
  have hx := (arith_excC hE).substP σS arith_σS
  have ha := (arith_avoidStartC hE.hit i₀).substP σS arith_σS
  unfold SucC
  exact ArithOn.ex (ArithOn.and (ArithOn.mem 0 (Primrec₂.natPair.comp (Primrec.const 3)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd))) (ArithOn.and
    (ArithOn.not (hx.comp (f := fun p : ℕ × ℕ => (p.1, (p.1, p.2))) (Primrec.pair Primrec.fst (Primrec.pair Primrec.fst Primrec.snd))))
    (ArithOn.not (ha.comp (f := fun p : ℕ × ℕ => (p.1, p.1)) (Primrec.pair Primrec.fst Primrec.fst)))))

theorem arith_nextC {D : HitData} (hD : D.Prim) (i₀ : ℕ) :
    ArithOn fun B (p : ℕ × ℕ) => NextC D i₀ B p.1 p.2 := by
  have ht := (arith_thinRowC hD i₀).substP σS arith_σS
  have hm : Primrec fun p : ℕ × ℕ => (p.1, (Nat.unpair p.2).2) :=
    Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have hk : ∀ c : ℕ, ArithOn fun _ (p : ℕ × ℕ) => (Nat.unpair p.2).1 = c := fun c =>
    ArithOn.eq (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const c)
  unfold NextC
  exact ArithOn.or (ArithOn.and (hk 0) (ht.comp (f := fun p : ℕ × ℕ => (p.1, (p.1, (Nat.unpair p.2).2))) (Primrec.pair Primrec.fst hm)))
    (ArithOn.or (ArithOn.and (hk 1) ((arith_listC 1 2).comp (f := fun p : ℕ × ℕ => (p.1, (Nat.unpair p.2).2)) hm)) (ArithOn.or (ArithOn.and
    (hk 2) ((arith_listC 2 3).comp (f := fun p : ℕ × ℕ => (p.1, (Nat.unpair p.2).2)) hm)) (ArithOn.and (hk 3) (arith_lenC.comp (f := fun p : ℕ × ℕ => (p.1, (Nat.unpair p.2).2)) hm))))

end E1154.CTM
