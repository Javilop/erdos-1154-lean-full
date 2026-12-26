import E1154.CTM.RowCodeGen

/-!
# Readings from finite bit tables, and the avoiding modification (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3, Proposition `tail`): the real `x` of the
generic path is read by finite ground tables, every binary digit being decided by the branches
of the path at finitely many coordinates. The tail system needs a `Reading` of core that gives
these digits on the generic path, satisfies the avoidance condition (6) of Theorem 6
(`AvoidWords`) for **every** table system, and is coded in a model. This file builds it.

* `BitData`, `bitsReading`: the entries deciding digit `j` are `bent (j + 1)`, each a list of
  requirements (the code of a coordinate and an initial node of its branch, as option codes)
  with a list of bits; digit `j` is `true` iff some satisfied entry has bit `j` true
  (`bitsReading_digit_of`: if some entry is satisfied and all satisfied entries agree, the digit
  is their bit).
* `avoidReading R i₀ k₀`: the blocks are `[0, N_0)` and `[N_k, N_{k+1})`, block `k` ending at
  `N_k`. Below block `k₀` the digits of `R`; in a block `k ≥ k₀`, if the word of length `N_k`
  made of the modified prefix and `R`'s digits in the block lies in `x (i₀, k)`, the block is
  replaced by the least block word that makes the word avoid `x (i₀, k)` (`blockStep`,
  `avoidW`). The modified word of length `N_k` is the one tested (`avoidReading_word`). A legal
  `x (i₀, k)` has at most `2^{B_k}` words and a block of level `k` has more than `2^{B_k}`
  completions (`Bk_lt_block`), so the modified reading avoids the words for any tables
  (`avoidWords_avoidReading`), and on paths where `R`'s words avoid from `k₀` on it is `R`
  (`avoidReading_eq`).
* Codes: the modified word is a primitive recursion on the level (`avoidW_eq_rec`), primitive
  recursive in the original word of length `N_j` and the piece (`primrec_avoidW`,
  `primrec_avoidOut`); the original word is described arithmetically (`OrigC`, `origC_iff`), so
  the evaluation `AvoidEvD` is arithmetical (`arith_avoidEvD`, `avoidEvD_iff`), and so is the
  digit code (`digitCode_avoid_iff`, `arith_digitCode_avoid`, through `RowCodeGen.DigitC`).

Oracles: `6` the range of `ι`, `10` the bit entries (`⟪j, encode e⟫` with `e ∈ bent (j + 1)`).

Search record (26 Dec 2026): core `Tables` (`Reading`, `Reading.word`, `AvoidWords`,
`Tables.Legal`, `IsOpt`), `Codes` (`Nk_succ`, `Bk_sq`, `ex_ge`, `Bk_even`, `Bk_pos`,
`Nk_strictMono`), `Norm` (`Bk_lt_Nk`), `Marking` (`word_succ`, `word_lt`, restated here as
`rword_succ`, `rword_lt` without the order on coordinates), WP5's `FinCode` (`fdec`, `fcode`,
`fdec_fcode`, `fcode_fdec`, `primrecPred_mem`, `primrec_pow2`, `primrec_Nk`), `RowCode`
(`mcode`, `digitCode`), `Arith` (`ArithOn`), WP3b's `RowCodeGen` (`vOf`, `pathOf`, `FunAsg`,
`DigitC`, `arith_digitC`, `digitC_iff`) and `TailCanon` (the `Sat`/`reqMoves` pattern, redone
here without the order); Mathlib's `Primrec.nat_rec'`, `Primrec.list_findIdx`,
`Primrec.list_foldr`. The lookup `vOf` is shown primitive recursive as in WP3b's `CodedCanon`
(`primrec_vOf_bits` here, to keep the files independent). Nothing in core, Mathlib or
topology-by-example modifies a reading so as to avoid given options; the construction is new.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154 Erdos1154.Arena

variable {J : Type}

/-! ## Readings from finite bit tables -/

/-- Finite bit tables. -/
structure BitData (J : Type) where
  /-- the coordinates, coded in `ℕ` -/
  ι : J ↪ ℕ
  /-- the entries deciding digit `j` are `bent (j + 1)`: requirement lists with lists of bits -/
  bent : ℕ → Set (List (ℕ × List ℕ) × List Bool)
  fin : ∀ n, (bent n).Finite

/-- `x` satisfies the requirements `req`: for each `r`, the coordinate coded `r.1` has branch
node `r.2`. -/
def SatAll (ι : J ↪ ℕ) (x : Path J) (req : List (ℕ × List ℕ)) : Prop :=
  ∀ r ∈ req, ∃ η, ι η = r.1 ∧ ∀ l (h : l < r.2.length), fcode (x (η, l)) = r.2[l]

/-- The moves a requirement looks at. -/
noncomputable def satMoves (ι : J ↪ ℕ) (r : ℕ × List ℕ) : Finset (Move J) := by
  classical exact if h : ∃ η, ι η = r.1 then
    (Finset.range r.2.length).image fun l => (h.choose, l) else ∅

theorem mem_satMoves {ι : J ↪ ℕ} {r : ℕ × List ℕ} {η : J} {l : ℕ} (hη : ι η = r.1)
    (hl : l < r.2.length) : (η, l) ∈ satMoves ι r := by
  classical
  have h : ∃ η, ι η = r.1 := ⟨η, hη⟩
  have he : h.choose = η := ι.injective (h.choose_spec.trans hη.symm)
  unfold satMoves
  rw [dite_eq_left h]
  exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, by rw [he]⟩

theorem satAll_congr {ι : J ↪ ℕ} {x y : Path J} {req : List (ℕ × List ℕ)}
    (h : ∀ r ∈ req, ∀ ν ∈ satMoves ι r, x ν = y ν) : SatAll ι x req ↔ SatAll ι y req := by
  unfold SatAll
  refine forall₂_congr fun r hr => exists_congr fun η => and_congr_right fun hη =>
    forall₂_congr fun l hl => ?_
  rw [h r hr _ (mem_satMoves hη hl)]

/-- The moves digit `j` looks at. -/
noncomputable def bitsMoves (D : BitData J) (j : ℕ) : Finset (Move J) := by
  classical exact (D.fin (j + 1)).toFinset.biUnion fun e => e.1.toFinset.biUnion (satMoves D.ι)

/-- **The reading of the bit tables.** -/
noncomputable def bitsReading (D : BitData J) : Reading J where
  digit j x := by
    classical exact decide (∃ e ∈ D.bent (j + 1), SatAll D.ι x e.1 ∧ e.2.getD j false = true)
  finite j := ⟨bitsMoves D j, fun x y hxy => by
    classical
    refine decide_eq_decide.mpr (exists_congr fun e => and_congr_right fun he =>
      and_congr_left fun _ => satAll_congr fun r hr ν hν => hxy ν ?_)
    unfold bitsMoves
    exact Finset.mem_biUnion.mpr ⟨e, (D.fin (j + 1)).mem_toFinset.mpr he,
      Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, hν⟩⟩⟩

theorem bitsReading_digit (D : BitData J) (j : ℕ) (x : Path J) :
    (bitsReading D).digit j x = true ↔
      ∃ e ∈ D.bent (j + 1), SatAll D.ι x e.1 ∧ e.2.getD j false = true := by
  simp only [bitsReading, decide_eq_true_iff]

/-- If some entry for digit `j` is satisfied and every satisfied entry has bit `j` equal to `d`,
digit `j` is `d`. -/
theorem bitsReading_digit_of (D : BitData J) {j : ℕ} {x : Path J} {d : Bool}
    (hex : ∃ e ∈ D.bent (j + 1), SatAll D.ι x e.1)
    (hall : ∀ e ∈ D.bent (j + 1), SatAll D.ι x e.1 → e.2.getD j false = d) :
    (bitsReading D).digit j x = d := by
  cases d with
  | true =>
    obtain ⟨e, he, hs⟩ := hex
    exact (bitsReading_digit D j x).mpr ⟨e, he, hs, hall e he hs⟩
  | false =>
    by_contra hne
    obtain ⟨e, he, hs, hb⟩ := (bitsReading_digit D j x).mp (by simpa using hne)
    rw [hall e he hs] at hb
    exact absurd hb (by decide)

/-! ## Words of a reading -/

theorem rword_succ (R : Reading J) (n : ℕ) (x : Path J) :
    R.word (n + 1) x = 2 * R.word n x + (if R.digit n x then 1 else 0) := by
  unfold Reading.word
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj := Finset.mem_range.mp hj
    split
    · rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
    · simp
  · simp

theorem rword_lt (R : Reading J) (n : ℕ) (x : Path J) : R.word n x < 2 ^ n := by
  induction n with
  | zero => simp [Reading.word]
  | succ n ih =>
    rw [rword_succ, pow_succ]
    split <;> omega

theorem rword_div (R : Reading J) (x : Path J) {n m : ℕ} (h : n ≤ m) :
    R.word m x / 2 ^ (m - n) = R.word n x := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul, rword_succ,
      show (2 * R.word m x + (if R.digit m x then 1 else 0)) / 2 = R.word m x by split <;> omega]
    exact ih

theorem rword_bit (R : Reading J) (x : Path J) {j n : ℕ} (hj : j < n) :
    R.word n x / 2 ^ (n - 1 - j) % 2 = if R.digit j x then 1 else 0 := by
  rw [show n - 1 - j = n - (j + 1) by omega, rword_div R x (show j + 1 ≤ n by omega), rword_succ]
  split <;> omega

/-- A word is determined by its digits. -/
theorem rword_eq_of_bits (R : Reading J) (x : Path J) : ∀ (n W : ℕ), W < 2 ^ n →
    (∀ j < n, R.digit j x = decide (W / 2 ^ (n - 1 - j) % 2 = 1)) → R.word n x = W
  | 0, W, hW, _ => by rw [pow_zero] at hW; simp [Reading.word]; omega
  | n + 1, W, hW, h => by
    have h1 : R.word n x = W / 2 := by
      refine rword_eq_of_bits R x n (W / 2) (by rw [pow_succ] at hW; omega) fun j hj => ?_
      rw [h j (by omega), Nat.div_div_eq_div_mul, ← pow_succ',
        show n - 1 - j + 1 = n + 1 - 1 - j by omega]
    rw [rword_succ, h1, h n (by omega), show n + 1 - 1 - n = 0 by omega, pow_zero, Nat.div_one]
    by_cases hW2 : W % 2 = 1 <;> simp [hW2] <;> omega

/-! ## Levels and blocks -/

theorem lt_Nk_self (j : ℕ) : j < Nk j := by
  have h1 := ex_ge j
  have h2 : ex j < 2 ^ ex j := Nat.lt_two_pow_self
  unfold Nk
  omega

theorem Nk_lt_Bk_succ (k : ℕ) : Nk k < Bk (k + 1) := by
  have he := ex_ge k
  show 2 ^ ex k < 2 ^ (2 ^ ex k / 2)
  apply Nat.pow_lt_pow_right (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, ex k = m + 2 := ⟨ex k - 2, by omega⟩
  rw [hm]
  have h1 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  omega

/-- **Counting**: a block of level `k + 1` has length more than `B_{k+1}`. -/
theorem Bk_lt_block (k : ℕ) : Bk (k + 1) < Nk (k + 1) - Nk k := by
  have h1 := Bk_sq (k + 1)
  have h2 := Nk_lt_Bk_succ k
  have h3 : 2 ≤ Bk (k + 1) := by
    obtain ⟨c, hc⟩ := Bk_even (k + 1)
    have := Bk_pos (k + 1)
    omega
  have h4 : Bk (k + 1) + Nk k < Nk (k + 1) := by nlinarith
  omega

/-! ## The avoiding modification -/

/-- The least `b < 2^L` such that `P 2^L + b` is not in the option coded `s` (`2^L` if there is
none). -/
def leastOut (L P s : ℕ) : ℕ :=
  (List.range (2 ^ L)).findIdx fun b => decide (P * 2 ^ L + b ∉ fdec s)

theorem leastOut_spec {L P s : ℕ} (h : ∃ b < 2 ^ L, P * 2 ^ L + b ∉ fdec s) :
    leastOut L P s < 2 ^ L ∧ P * 2 ^ L + leastOut L P s ∉ fdec s := by
  have hex : ∃ b ∈ List.range (2 ^ L), decide (P * 2 ^ L + b ∉ fdec s) = true := by
    obtain ⟨b, hb, hn⟩ := h
    exact ⟨b, List.mem_range.mpr hb, decide_eq_true hn⟩
  unfold leastOut
  have hlt := List.findIdx_lt_length_of_exists hex
  have hp := List.findIdx_getElem (w := hlt)
  simp only [List.getElem_range] at hp
  rw [List.length_range] at hlt
  exact ⟨hlt, of_decide_eq_true hp⟩

/-- The low part of a block (see `blockStep`). -/
def blockLow (k₀ k L P o s : ℕ) : ℕ :=
  if k₀ ≤ k ∧ P * 2 ^ L + o % 2 ^ L ∈ fdec s ∧ leastOut L P s < 2 ^ L then leastOut L P s
  else o % 2 ^ L

/-- One block of the modification at level `k`: the modified prefix `P`, the block length `L`,
the original word `o` (its last `L` bits are the block) and the code `s` of the option to
avoid. From level `k₀` on, if `P 2^L + (o mod 2^L)` lies in the option, the block is the least
one that avoids it, if any. -/
def blockStep (k₀ k L P o s : ℕ) : ℕ := P * 2 ^ L + blockLow k₀ k L P o s

theorem blockLow_lt (k₀ k L P o s : ℕ) : blockLow k₀ k L P o s < 2 ^ L := by
  unfold blockLow
  split_ifs with h
  · exact h.2.2
  · exact Nat.mod_lt _ (Nat.two_pow_pos L)

theorem blockStep_div (k₀ k L P o s : ℕ) : blockStep k₀ k L P o s / 2 ^ L = P := by
  unfold blockStep
  rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L),
    Nat.div_eq_of_lt (blockLow_lt k₀ k L P o s), zero_add]

theorem blockStep_lt {k₀ k L P o s m : ℕ} (hP : P < 2 ^ m) :
    blockStep k₀ k L P o s < 2 ^ (m + L) := by
  unfold blockStep
  have h := blockLow_lt k₀ k L P o s
  rw [pow_add]
  calc P * 2 ^ L + blockLow k₀ k L P o s < P * 2 ^ L + 2 ^ L := by omega
    _ = (P + 1) * 2 ^ L := by ring
    _ ≤ 2 ^ m * 2 ^ L := Nat.mul_le_mul_right _ hP

theorem blockStep_of_not {k₀ k L P o s : ℕ} (h : ¬ (k₀ ≤ k ∧ P * 2 ^ L + o % 2 ^ L ∈ fdec s)) :
    blockStep k₀ k L P o s = P * 2 ^ L + o % 2 ^ L := by
  unfold blockStep blockLow
  rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]

/-- From level `k₀` on, a block with more completions than the option has words avoids it. -/
theorem blockStep_not_mem {k₀ k L P o s : ℕ} (hk : k₀ ≤ k) (hc : (fdec s).card < 2 ^ L) :
    blockStep k₀ k L P o s ∉ fdec s := by
  by_cases hm : P * 2 ^ L + o % 2 ^ L ∈ fdec s
  · have hex : ∃ b < 2 ^ L, P * 2 ^ L + b ∉ fdec s := by
      have hcard : ((Finset.range (2 ^ L)).image fun b => P * 2 ^ L + b).card = 2 ^ L := by
        rw [Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range]
      obtain ⟨e, he, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := fdec s)
        (t := (Finset.range (2 ^ L)).image fun b => P * 2 ^ L + b) (by rw [hcard]; exact hc)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      exact ⟨b, Finset.mem_range.mp hb, hn⟩
    obtain ⟨hlt, hn⟩ := leastOut_spec hex
    unfold blockStep blockLow
    rw [ite_eq_left ⟨hk, hm, hlt⟩]
    exact hn
  · rw [blockStep_of_not fun h => hm h.2]
    exact hm

/-- The modified word of length `N_k`, from the original words `o k` (of length `N_k`) and the
codes `s k` of the options to avoid. -/
def avoidW (k₀ : ℕ) (o s : ℕ → ℕ) : ℕ → ℕ
  | 0 => blockStep k₀ 0 (Nk 0) 0 (o 0) (s 0)
  | k + 1 => blockStep k₀ (k + 1) (Nk (k + 1) - Nk k) (avoidW k₀ o s k) (o (k + 1)) (s (k + 1))

theorem avoidW_lt (k₀ : ℕ) (o s : ℕ → ℕ) (k : ℕ) : avoidW k₀ o s k < 2 ^ Nk k := by
  induction k with
  | zero =>
    show blockStep k₀ 0 (Nk 0) 0 (o 0) (s 0) < 2 ^ Nk 0
    simpa using blockStep_lt (k₀ := k₀) (k := 0) (L := Nk 0) (o := o 0) (s := s 0) (m := 0)
      (P := 0) (by norm_num)
  | succ k ih =>
    show blockStep k₀ (k + 1) (Nk (k + 1) - Nk k) (avoidW k₀ o s k) (o (k + 1)) (s (k + 1)) <
      2 ^ Nk (k + 1)
    have h := blockStep_lt (k₀ := k₀) (k := k + 1) (L := Nk (k + 1) - Nk k) (o := o (k + 1))
      (s := s (k + 1)) ih
    have h2 := Nk_strictMono (show k < k + 1 by omega)
    rwa [show Nk k + (Nk (k + 1) - Nk k) = Nk (k + 1) by omega] at h

theorem avoidW_div (k₀ : ℕ) (o s : ℕ → ℕ) {k k' : ℕ} (h : k ≤ k') :
    avoidW k₀ o s k' / 2 ^ (Nk k' - Nk k) = avoidW k₀ o s k := by
  induction k', h using Nat.le_induction with
  | base => simp
  | succ k' hkk' ih =>
    have h1 := Nk_strictMono.monotone hkk'
    have h2 := Nk_strictMono (show k' < k' + 1 by omega)
    rw [show Nk (k' + 1) - Nk k = (Nk (k' + 1) - Nk k') + (Nk k' - Nk k) by omega, pow_add,
      ← Nat.div_div_eq_div_mul]
    show blockStep k₀ (k' + 1) (Nk (k' + 1) - Nk k') (avoidW k₀ o s k') (o (k' + 1))
      (s (k' + 1)) / _ / _ = _
    rw [blockStep_div, ih]

theorem avoidW_bit (k₀ : ℕ) (o s : ℕ → ℕ) {j k k' : ℕ} (hk : k ≤ k') (hj : j < Nk k) :
    avoidW k₀ o s k' / 2 ^ (Nk k' - 1 - j) = avoidW k₀ o s k / 2 ^ (Nk k - 1 - j) := by
  have h1 := Nk_strictMono.monotone hk
  rw [show Nk k' - 1 - j = (Nk k' - Nk k) + (Nk k - 1 - j) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, avoidW_div k₀ o s hk]

theorem avoidW_congr {k₀ : ℕ} {o o' s s' : ℕ → ℕ} {n : ℕ} (ho : ∀ k ≤ n, o k = o' k)
    (hs : ∀ k ≤ n, s k = s' k) : avoidW k₀ o s n = avoidW k₀ o' s' n := by
  induction n with
  | zero =>
    show blockStep k₀ 0 (Nk 0) 0 (o 0) (s 0) = blockStep k₀ 0 (Nk 0) 0 (o' 0) (s' 0)
    rw [ho 0 le_rfl, hs 0 le_rfl]
  | succ n ih =>
    show blockStep k₀ (n + 1) (Nk (n + 1) - Nk n) (avoidW k₀ o s n) (o (n + 1)) (s (n + 1)) =
      blockStep k₀ (n + 1) (Nk (n + 1) - Nk n) (avoidW k₀ o' s' n) (o' (n + 1)) (s' (n + 1))
    rw [ih (fun k hk => ho k (by omega)) (fun k hk => hs k (by omega)), ho _ le_rfl,
      hs _ le_rfl]

/-- From level `k₀` on, the modified word avoids every option with at most `2^{B_k}` words. -/
theorem avoidW_not_mem {k₀ : ℕ} {o s : ℕ → ℕ} {k : ℕ} (hk : k₀ ≤ k)
    (hc : (fdec (s k)).card ≤ 2 ^ Bk k) : avoidW k₀ o s k ∉ fdec (s k) := by
  cases k with
  | zero =>
    exact blockStep_not_mem hk
      (lt_of_le_of_lt hc (Nat.pow_lt_pow_right (by norm_num) (Bk_lt_Nk 0)))
  | succ k =>
    exact blockStep_not_mem hk
      (lt_of_le_of_lt hc (Nat.pow_lt_pow_right (by norm_num) (Bk_lt_block k)))

/-- If the original words are coherent and avoid the options from `k₀` on, nothing is
modified. -/
theorem avoidW_eq_of {k₀ : ℕ} {o s : ℕ → ℕ} (h0 : o 0 < 2 ^ Nk 0)
    (hcoh : ∀ k, o (k + 1) / 2 ^ (Nk (k + 1) - Nk k) = o k)
    (hout : ∀ k ≥ k₀, o k ∉ fdec (s k)) (k : ℕ) : avoidW k₀ o s k = o k := by
  induction k with
  | zero =>
    have hc : 0 * 2 ^ Nk 0 + o 0 % 2 ^ Nk 0 = o 0 := by rw [Nat.mod_eq_of_lt h0]; simp
    show blockStep k₀ 0 (Nk 0) 0 (o 0) (s 0) = o 0
    rw [blockStep_of_not, hc]
    rw [hc]
    exact fun h => hout 0 h.1 h.2
  | succ k ih =>
    have hc : o k * 2 ^ (Nk (k + 1) - Nk k) + o (k + 1) % 2 ^ (Nk (k + 1) - Nk k) = o (k + 1) := by
      rw [← hcoh k]
      exact Nat.div_add_mod' _ _
    show blockStep k₀ (k + 1) (Nk (k + 1) - Nk k) (avoidW k₀ o s k) (o (k + 1)) (s (k + 1)) =
      o (k + 1)
    rw [ih, blockStep_of_not, hc]
    rw [hc]
    exact fun h => hout (k + 1) h.1 h.2

/-- The modified word of length `N_k` on the path `x`. -/
def avoidWord (R : Reading J) (i₀ : J) (k₀ : ℕ) (x : Path J) (k : ℕ) : ℕ :=
  avoidW k₀ (fun k => R.word (Nk k) x) (fun k => fcode (x (i₀, k))) k

/-- **The avoiding modification** of the reading `R` at the coordinate `i₀`, from level `k₀`:
digit `j` is digit `j` of the modified word of length `N_j`. -/
def avoidReading (R : Reading J) (i₀ : J) (k₀ : ℕ) : Reading J where
  digit j x := decide (avoidWord R i₀ k₀ x j / 2 ^ (Nk j - 1 - j) % 2 = 1)
  finite j := by
    classical
    choose S hS using R.finite
    refine ⟨(Finset.range (j + 1)).image (fun k => (i₀, k)) ∪ (Finset.range (Nk j)).biUnion S,
      fun x y hxy => ?_⟩
    have hd : ∀ i < Nk j, R.digit i x = R.digit i y := fun i hi =>
      hS i x y fun μ hμ => hxy μ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hμ⟩))
    have hw : ∀ k ≤ j, R.word (Nk k) x = R.word (Nk k) y := fun k hk => by
      have := Nk_strictMono.monotone hk
      unfold Reading.word
      exact Finset.sum_congr rfl fun i hi => by
        rw [hd i (by have := Finset.mem_range.mp hi; omega)]
    have hs : ∀ k ≤ j, fcode (x (i₀, k)) = fcode (y (i₀, k)) := fun k hk => by
      rw [hxy (i₀, k) (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))]
    show decide (avoidWord R i₀ k₀ x j / 2 ^ (Nk j - 1 - j) % 2 = 1) =
      decide (avoidWord R i₀ k₀ y j / 2 ^ (Nk j - 1 - j) % 2 = 1)
    rw [show avoidWord R i₀ k₀ x j = avoidWord R i₀ k₀ y j from avoidW_congr hw hs]

theorem avoidReading_digit_lt (R : Reading J) (i₀ : J) (k₀ : ℕ) (x : Path J) {j k : ℕ}
    (hj : j < Nk k) : (avoidReading R i₀ k₀).digit j x =
      decide (avoidWord R i₀ k₀ x k / 2 ^ (Nk k - 1 - j) % 2 = 1) := by
  show decide (avoidWord R i₀ k₀ x j / 2 ^ (Nk j - 1 - j) % 2 = 1) = _
  unfold avoidWord
  rw [← avoidW_bit k₀ (fun k => R.word (Nk k) x) (fun k => fcode (x (i₀, k)))
    (le_max_left j k) (lt_Nk_self j),
    avoidW_bit k₀ (fun k => R.word (Nk k) x) (fun k => fcode (x (i₀, k))) (le_max_right j k) hj]

/-- The word of length `N_k` of the modified reading is the modified word. -/
theorem avoidReading_word (R : Reading J) (i₀ : J) (k₀ : ℕ) (x : Path J) (k : ℕ) :
    (avoidReading R i₀ k₀).word (Nk k) x = avoidWord R i₀ k₀ x k :=
  rword_eq_of_bits _ x _ _ (avoidW_lt _ _ _ k) fun _ hj => avoidReading_digit_lt R i₀ k₀ x hj

/-- **Condition (6) for every table system.** -/
theorem avoidWords_avoidReading [LinearOrder J] (R : Reading J) (i₀ : J) (k₀ : ℕ)
    (T : Tables J) : AvoidWords T (avoidReading R i₀ k₀) i₀ := by
  refine ⟨k₀, fun x hx k hk => ?_⟩
  rw [avoidReading_word]
  have hc : (fdec (fcode (x (i₀, k)))).card ≤ 2 ^ Bk k := by
    rw [fdec_fcode]
    exact (T.isOpt (i₀, k) x _ (hx (i₀, k))).2
  have h := avoidW_not_mem (o := fun k => R.word (Nk k) x) (s := fun k => fcode (x (i₀, k)))
    hk hc
  rw [fdec_fcode] at h
  exact h

/-- **Agreement**: on a path where the words of `R` avoid the options from `k₀` on, the
modified reading is `R`. -/
theorem avoidReading_eq (R : Reading J) (i₀ : J) (k₀ : ℕ) {x : Path J}
    (hx : ∀ k ≥ k₀, R.word (Nk k) x ∉ x (i₀, k)) (j : ℕ) :
    (avoidReading R i₀ k₀).digit j x = R.digit j x := by
  have hW : ∀ k, avoidWord R i₀ k₀ x k = R.word (Nk k) x :=
    avoidW_eq_of (o := fun k => R.word (Nk k) x) (s := fun k => fcode (x (i₀, k)))
      (rword_lt R _ x) (fun k => rword_div R x (Nk_strictMono (show k < k + 1 by omega)).le)
      (fun k hk => by simpa [fdec_fcode] using hx k hk)
  show decide (avoidWord R i₀ k₀ x j / 2 ^ (Nk j - 1 - j) % 2 = 1) = R.digit j x
  rw [hW, rword_bit R x (lt_Nk_self j)]
  cases R.digit j x <;> simp

/-! ## Primitive recursion -/

/-- The lookup in a piece is primitive recursive (as `CodedCanon.primrec_vOf`). -/
theorem primrec_vOf_bits : Primrec₂ vOf := by
  have e : ∀ (b : Asg) (k : ℕ), vOf b k = b.foldr (fun p acc => if p.1 = k then p.2 else acc) 0 := by
    intro b k
    induction b with
    | nil => rfl
    | cons p b ih =>
      unfold vOf at ih ⊢
      by_cases h : p.1 = k
      · simp [h]
      · simp [h, ih]
  have : Primrec fun q : Asg × ℕ => q.1.foldr (fun p acc => if p.1 = q.2 then p.2 else acc) 0 :=
    Primrec.list_foldr (h := fun q (z : (ℕ × ℕ) × ℕ) => if z.1.1 = q.2 then z.1.2 else z.2)
      Primrec.fst (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
  exact this.of_eq fun q => (e q.1 q.2).symm

section Prim

variable {α : Type*} [Primcodable α]

theorem primrecPred_fdec_mem {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a ∈ fdec (g a) :=
  PrimrecPred.of_eq (p := fun a => (g a, f a).2 ∈ fdec (g a, f a).1)
    (primrecPred_mem.comp (Primrec.pair hg hf)) fun _ => Iff.rfl

theorem primrec_leastOut {L P s : α → ℕ} (hL : Primrec L) (hP : Primrec P) (hs : Primrec s) :
    Primrec fun a => leastOut (L a) (P a) (s a) := by
  unfold leastOut
  refine Primrec.list_findIdx (Primrec.list_range.comp (primrec_pow2.comp hL)) ?_
  have : PrimrecPred fun q : α × ℕ => ¬ (P q.1 * 2 ^ L q.1 + q.2 ∈ fdec (s q.1)) := by
    refine PrimrecPred.not (primrecPred_fdec_mem ?_ (hs.comp Primrec.fst))
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (hP.comp Primrec.fst)
      (primrec_pow2.comp (hL.comp Primrec.fst))) Primrec.snd
  exact this.decide

theorem primrec_blockStep (k₀ : ℕ) {k L P o s : α → ℕ} (hk : Primrec k) (hL : Primrec L)
    (hP : Primrec P) (ho : Primrec o) (hs : Primrec s) :
    Primrec fun a => blockStep k₀ (k a) (L a) (P a) (o a) (s a) := by
  have h2L : Primrec fun a => 2 ^ L a := primrec_pow2.comp hL
  have hc : Primrec fun a => P a * 2 ^ L a + o a % 2 ^ L a :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hP h2L) (Primrec.nat_mod.comp ho h2L)
  have hl := primrec_leastOut hL hP hs
  unfold blockStep blockLow
  refine Primrec.nat_add.comp (Primrec.nat_mul.comp hP h2L)
    (Primrec.ite ?_ hl (Primrec.nat_mod.comp ho h2L))
  refine PrimrecPred.and (Primrec.nat_le.comp (Primrec.const k₀) hk)
    (PrimrecPred.and ?_ (Primrec.nat_lt.comp hl h2L))
  exact primrecPred_fdec_mem hc hs

theorem avoidW_eq_rec (k₀ : ℕ) (o s : ℕ → ℕ) (n : ℕ) :
    avoidW k₀ o s n = Nat.rec (motive := fun _ => ℕ) (blockStep k₀ 0 (Nk 0) 0 (o 0) (s 0))
      (fun k W => blockStep k₀ (k + 1) (Nk (k + 1) - Nk k) W (o (k + 1)) (s (k + 1))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun W => blockStep k₀ (n + 1) (Nk (n + 1) - Nk n) W (o (n + 1)) (s (n + 1)))
      ih

/-- **The modified word is primitive recursive** in the original words and the codes of the
options. -/
theorem primrec_avoidW (k₀ : ℕ) {o s : α → ℕ → ℕ} {n : α → ℕ} (ho : Primrec₂ o)
    (hs : Primrec₂ s) (hn : Primrec n) : Primrec fun a => avoidW k₀ (o a) (s a) (n a) := by
  have hg : Primrec fun a => blockStep k₀ 0 (Nk 0) 0 (o a 0) (s a 0) :=
    primrec_blockStep k₀ (Primrec.const 0) (Primrec.const _) (Primrec.const 0)
      (ho.comp Primrec.id (Primrec.const 0)) (hs.comp Primrec.id (Primrec.const 0))
  have h1 : Primrec fun q : α × (ℕ × ℕ) => q.2.1 + 1 :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
  have hh : Primrec₂ fun a (p : ℕ × ℕ) => blockStep k₀ (p.1 + 1) (Nk (p.1 + 1) - Nk p.1) p.2
      (o a (p.1 + 1)) (s a (p.1 + 1)) :=
    primrec_blockStep k₀ h1 (Primrec.nat_sub.comp (primrec_Nk.comp h1)
      (primrec_Nk.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd) (ho.comp Primrec.fst h1) (hs.comp Primrec.fst h1)
  exact (Primrec.nat_rec' hn hg hh).of_eq fun a => (avoidW_eq_rec k₀ (o a) (s a) (n a)).symm

end Prim

/-! ## The coded evaluation -/

/-- `SatAll` on the canonical path of `b`, coded (oracle `6` the range of `ι`). -/
def SatC (O : Oracle) (b : Asg) (req : List (ℕ × List ℕ)) : Prop :=
  ∀ r, r ∈ req → r.1 ∈ O 6 ∧ ∀ l, l < r.2.length → vOf b (Nat.pair r.1 l) = r.2.getD l 0

/-- Digit `i` of the bits reading is `true` on the canonical path of `b`, coded (oracle `10`
the bit entries). -/
def BitTrueC (O : Oracle) (i : ℕ) (b : Asg) : Prop :=
  ∃ e : List (ℕ × List ℕ) × List Bool, Nat.pair i (encode e) ∈ O 10 ∧ SatC O b e.1 ∧
    e.2.getD i false = true

/-- `w` is the word of length `N` of the bits reading on the canonical path of `b`, coded. -/
def OrigC (O : Oracle) (b : Asg) (N w : ℕ) : Prop :=
  w < 2 ^ N ∧ ∀ i, i < N → (w / 2 ^ (N - 1 - i) % 2 = 1 ↔ BitTrueC O i b)

/-- The code of the modified digit `j`, from the original word `w` of length `N_j` and the piece
`b` (with `c₀` the code of the coordinate `i₀`). -/
def avoidOut (c₀ k₀ j w : ℕ) (b : Asg) : ℕ :=
  if avoidW k₀ (fun k => w / 2 ^ (Nk j - Nk k)) (fun k => vOf b (Nat.pair c₀ k)) j /
    2 ^ (Nk j - 1 - j) % 2 = 1 then 1 else 0

/-- **The evaluation of the avoiding reading**, coded: digit `j` of
`avoidReading (bitsReading D) i₀ k₀` on the canonical path of `b` has code `c`, for
`c₀ = D.ι i₀`. -/
def AvoidEvD (c₀ k₀ : ℕ) (O : Oracle) (j : ℕ) (b : Asg) (c : ℕ) : Prop :=
  ∃ w, OrigC O b (Nk j) w ∧ c = avoidOut c₀ k₀ j w b

theorem primrec_avoidOut (c₀ k₀ : ℕ) :
    Primrec fun q : (ℕ × Asg × ℕ) × ℕ => avoidOut c₀ k₀ q.1.1 q.2 q.1.2.1 := by
  have hj : Primrec fun q : (ℕ × Asg × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun q : (ℕ × Asg × ℕ) × ℕ => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hA : Primrec fun q : (ℕ × Asg × ℕ) × ℕ => avoidW k₀ (fun k => q.2 / 2 ^ (Nk q.1.1 - Nk k))
      (fun k => vOf q.1.2.1 (Nat.pair c₀ k)) q.1.1 := by
    refine primrec_avoidW k₀ ?_ ?_ hj
    · exact Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (primrec_pow2.comp (Primrec.nat_sub.comp (primrec_Nk.comp (hj.comp Primrec.fst))
          (primrec_Nk.comp Primrec.snd)))
    · exact primrec_vOf_bits.comp (hb.comp Primrec.fst)
        (Primrec₂.natPair.comp (Primrec.const c₀) Primrec.snd)
  unfold avoidOut
  refine Primrec.ite ?_ (Primrec.const 1) (Primrec.const 0)
  exact Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hA
    (primrec_pow2.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp (primrec_Nk.comp hj)
      (Primrec.const 1)) hj))) (Primrec.const 2)) (Primrec.const 1)

theorem arith_satC : ArithOn fun O (q : Asg × List (ℕ × List ℕ)) => SatC O q.1 q.2 := by
  unfold SatC
  refine ArithOn.all (ArithOn.imp (ArithOn.listMem Primrec.snd (Primrec.snd.comp Primrec.fst))
    (ArithOn.and ?_ (ArithOn.all (ArithOn.imp ?_ ?_))))
  · exact ArithOn.mem 6 (Primrec.fst.comp Primrec.snd)
  · exact ArithOn.lt Primrec.snd
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  · exact ArithOn.eq (primrec_vOf_bits.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)

theorem arith_bitTrueC : ArithOn fun O (q : ℕ × Asg) => BitTrueC O q.1 q.2 := by
  unfold BitTrueC
  refine ArithOn.ex (ArithOn.and ?_ (ArithOn.and ?_ ?_))
  · exact ArithOn.mem 10 (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.encode.comp Primrec.snd))
  · exact arith_satC.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))
  · exact ArithOn.eq ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)) (Primrec.const true)

theorem arith_origC : ArithOn fun O (q : Asg × ℕ × ℕ) => OrigC O q.1 q.2.1 q.2.2 := by
  unfold OrigC
  refine ArithOn.and (ArithOn.lt (Primrec.snd.comp Primrec.snd)
    (primrec_pow2.comp (Primrec.fst.comp Primrec.snd)))
    (ArithOn.all (ArithOn.imp (ArithOn.lt Primrec.snd
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (ArithOn.iff ?_ ?_)))
  · exact ArithOn.eq (Primrec.nat_mod.comp (Primrec.nat_div.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (primrec_pow2.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) Primrec.snd)))
      (Primrec.const 2)) (Primrec.const 1)
  · exact arith_bitTrueC.comp (Primrec.pair Primrec.snd (Primrec.fst.comp Primrec.fst))

/-- **The coded evaluation is arithmetical**, uniformly in the oracles and in `(c₀, k₀)`. -/
theorem arith_avoidEvD (c₀ k₀ : ℕ) :
    ArithOn fun O (t : ℕ × Asg × ℕ) => AvoidEvD c₀ k₀ O t.1 t.2.1 t.2.2 := by
  unfold AvoidEvD
  refine ArithOn.ex (ArithOn.and ?_ ?_)
  · exact arith_origC.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (primrec_Nk.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  · exact ArithOn.eq (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (primrec_avoidOut c₀ k₀)

/-! ## The coded evaluation is the evaluation -/

theorem fcode_pathOf_eq (ι : J ↪ ℕ) (b : Asg) (η : J) (l : ℕ) :
    fcode (pathOf ι b (η, l)) = vOf b (Nat.pair (ι η) l) := by
  unfold pathOf
  rw [fcode_fdec]
  rfl

section Sem

variable (D : BitData J) {O : Oracle}

theorem satC_iff (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m) (b : Asg) (req : List (ℕ × List ℕ)) :
    SatC O b req ↔ SatAll D.ι (pathOf D.ι b) req := by
  unfold SatC SatAll
  refine forall₂_congr fun r _ => ?_
  rw [hO6]
  constructor
  · rintro ⟨⟨η, hη⟩, h⟩
    refine ⟨η, hη, fun l hl => ?_⟩
    rw [fcode_pathOf_eq, hη, h l hl, List.getD_eq_getElem _ _ hl]
  · rintro ⟨η, hη, h⟩
    refine ⟨⟨η, hη⟩, fun l hl => ?_⟩
    rw [← hη, ← fcode_pathOf_eq, h l hl, List.getD_eq_getElem _ _ hl]

theorem mem_bitOracle_iff
    (hO10 : ∀ n, n ∈ O 10 ↔ ∃ j e, n = Nat.pair j (encode e) ∧ e ∈ D.bent (j + 1)) (i : ℕ)
    (e : List (ℕ × List ℕ) × List Bool) : Nat.pair i (encode e) ∈ O 10 ↔ e ∈ D.bent (i + 1) := by
  rw [hO10]
  constructor
  · rintro ⟨j, e', he, h⟩
    obtain ⟨rfl, h2⟩ := Nat.pair_eq_pair.mp he
    rwa [encode_injective h2]
  · intro h
    exact ⟨i, e, rfl, h⟩

theorem bitTrueC_iff (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO10 : ∀ n, n ∈ O 10 ↔ ∃ j e, n = Nat.pair j (encode e) ∧ e ∈ D.bent (j + 1)) (i : ℕ)
    (b : Asg) : BitTrueC O i b ↔ (bitsReading D).digit i (pathOf D.ι b) = true := by
  rw [bitsReading_digit]
  unfold BitTrueC
  exact exists_congr fun e => by rw [mem_bitOracle_iff D hO10, satC_iff D hO6]

theorem origC_iff (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO10 : ∀ n, n ∈ O 10 ↔ ∃ j e, n = Nat.pair j (encode e) ∧ e ∈ D.bent (j + 1)) (b : Asg)
    (N w : ℕ) : OrigC O b N w ↔ w = (bitsReading D).word N (pathOf D.ι b) := by
  constructor
  · rintro ⟨hw, h⟩
    refine (rword_eq_of_bits _ _ N w hw fun j hj => ?_).symm
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h j hj, bitTrueC_iff D hO6 hO10]
  · rintro rfl
    refine ⟨rword_lt _ N _, fun i hi => ?_⟩
    rw [rword_bit _ _ hi, bitTrueC_iff D hO6 hO10]
    cases (bitsReading D).digit i (pathOf D.ι b) <;> simp

/-- **The coded evaluation is the evaluation** of `avoidReading (bitsReading D) i₀ k₀` on
canonical paths. -/
theorem avoidEvD_iff (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO10 : ∀ n, n ∈ O 10 ↔ ∃ j e, n = Nat.pair j (encode e) ∧ e ∈ D.bent (j + 1)) (i₀ : J)
    (k₀ : ℕ) : ∀ j b c, FunAsg D.ι b → (AvoidEvD (D.ι i₀) k₀ O j b c ↔
      encode ((avoidReading (bitsReading D) i₀ k₀).digit j (pathOf D.ι b)) = c) := by
  intro j b c _
  unfold AvoidEvD
  simp only [origC_iff D hO6 hO10, exists_eq_left]
  have e : avoidOut (D.ι i₀) k₀ j ((bitsReading D).word (Nk j) (pathOf D.ι b)) b =
      encode ((avoidReading (bitsReading D) i₀ k₀).digit j (pathOf D.ι b)) := by
    unfold avoidOut
    show _ = encode (decide (avoidWord (bitsReading D) i₀ k₀ (pathOf D.ι b) j /
      2 ^ (Nk j - 1 - j) % 2 = 1))
    unfold avoidWord
    rw [avoidW_congr (o' := fun k => (bitsReading D).word (Nk k) (pathOf D.ι b))
      (s' := fun k => fcode (pathOf D.ι b (i₀, k)))
      (fun k hk => rword_div _ _ (Nk_strictMono.monotone hk))
      (fun k _ => (fcode_pathOf_eq D.ι b i₀ k).symm)]
    split_ifs with h <;> simp [h]
  rw [e, eq_comm]

/-- **The digit code of the avoiding reading**, through `RowCodeGen.DigitC`. -/
theorem digitCode_avoid_iff [LinearOrder J] (hO6 : ∀ m, m ∈ O 6 ↔ ∃ ξ, D.ι ξ = m)
    (hO10 : ∀ n, n ∈ O 10 ↔ ∃ j e, n = Nat.pair j (encode e) ∧ e ∈ D.bent (j + 1)) (i₀ : J)
    (k₀ : ℕ) (n : ℕ) :
    DigitC (AvoidEvD (D.ι i₀) k₀) 6 O n ↔
      n ∈ digitCode D.ι (avoidReading (bitsReading D) i₀ k₀) :=
  digitC_iff _ hO6 (avoidEvD_iff D hO6 hO10 i₀ k₀) n

end Sem

/-- **The digit code is arithmetical**, uniformly in the oracles and in `(c₀, k₀)`. -/
theorem arith_digitCode_avoid (c₀ k₀ : ℕ) : ArithOn fun O n => DigitC (AvoidEvD c₀ k₀) 6 O n :=
  arith_digitC (arith_avoidEvD c₀ k₀) 6

end E1154.CTM
