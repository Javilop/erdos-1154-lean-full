import E1154.CTM.Arith
import E1154.Game

/-!
# Natural-number codes of options and families (WP5)

A finite set of naturals `s` is coded by `fcode s = ∑ i ∈ s, 2 ^ i` (core `Game.lean`), and a
natural `n` decodes to its set of binary digits `fdec n` (Mathlib's `Finset.equivBitIndices`; this is also the coding
`code`/`fs` of topology-by-example's `FilterMiller`). Options are finite sets of words, so an
option is coded by `fcode`, and a family of options `F` by `gcode F = fcode (F.image fcode)` (both from core,
where the canonical choices of the game are least for these codes).
Membership is primitive recursive, and the norm `wd k` is arithmetical.

Search record (25 Dec 2026): Mathlib `Finset.equivBitIndices`, `Nat.bitIndices`,
`Nat.mem_bitIndices` give the bijection; nothing in Mathlib states primitive recursiveness of
binary digits or of cardinality of coded sets. topology-by-example's `FilterMiller.code`/`fs`
is the same coding on the set-theoretic side (`Term.finMem`, `Term.finCard`), not usable here
because core does not depend on it.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-- The finite set with a given code: the binary digits. -/
def fdec (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

theorem fdec_fcode (s : Finset ℕ) : fdec (fcode s) = s :=
  Finset.equivBitIndices.apply_symm_apply s

theorem fcode_fdec (n : ℕ) : fcode (fdec n) = n :=
  Finset.equivBitIndices.symm_apply_apply n

theorem fdec_injective : Function.Injective fdec := fun m n h => by
  rw [← fcode_fdec m, h, fcode_fdec]

theorem mem_fdec {i n : ℕ} : i ∈ fdec n ↔ n / 2 ^ i % 2 = 1 := by
  rw [fdec, List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [Nat.one_and_eq_mod_two, h]

theorem lt_of_mem_fdec {i n : ℕ} (h : i ∈ fdec n) : i < n := by
  rw [fdec, List.mem_toFinset] at h
  exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.two_pow_le_of_mem_bitIndices h)

theorem pow2_eq_rec (i : ℕ) : 2 ^ i = Nat.rec 1 (fun _ p => 2 * p) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ, ih, mul_comm]

theorem primrec_pow2 : Primrec fun i : ℕ => 2 ^ i :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq
    fun i => (pow2_eq_rec i).symm

theorem primrec_pow2' {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => 2 ^ f a :=
  primrec_pow2.comp hf

/-- Membership in a coded set is primitive recursive. -/
theorem primrecPred_mem : PrimrecPred fun p : ℕ × ℕ => p.2 ∈ fdec p.1 :=
  PrimrecPred.of_eq (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (primrec_pow2.comp Primrec.snd)) (Primrec.const 2)) (Primrec.const 1))
    fun _ => mem_fdec.symm

/-- Membership in a coded set at primitive recursive arguments is arithmetical. -/
theorem ArithOn.fmem {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    ArithOn fun _ a => f a ∈ fdec (g a) :=
  have h : PrimrecPred fun a => f a ∈ fdec (g a) :=
    PrimrecPred.of_eq (p := fun a => (g a, f a).2 ∈ fdec (g a, f a).1)
      (primrecPred_mem.comp (Primrec.pair hg hf)) fun _ => Iff.rfl
  ArithOn.prim h

/-- The cardinality of a coded set. -/
theorem card_fdec (n : ℕ) : (fdec n).card =
    (List.range n).foldl (fun c i => c + if n / 2 ^ i % 2 = 1 then 1 else 0) 0 := by
  have key : ∀ (l : List ℕ) (c : ℕ), l.foldl (fun c i => c + if n / 2 ^ i % 2 = 1 then 1 else 0) c
      = c + (l.filter fun i => n / 2 ^ i % 2 = 1).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro c
      rw [List.foldl_cons, ih, List.filter_cons]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
  rw [key, zero_add]
  have : fdec n = ((List.range n).filter fun i => n / 2 ^ i % 2 = 1).toFinset := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => ⟨lt_of_mem_fdec h, mem_fdec.mp h⟩, fun h => mem_fdec.mpr h.2⟩
  rw [this, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

theorem primrec_card : Primrec fun n => (fdec n).card := by
  have : Primrec fun n : ℕ => (List.range n).foldl
      (fun c i => c + if n / 2 ^ i % 2 = 1 then 1 else 0) 0 := by
    refine Primrec.list_foldl (h := fun n (p : ℕ × ℕ) => p.1 + if n / 2 ^ p.2 % 2 = 1 then 1 else 0)
      Primrec.list_range (Primrec.const 0) ?_
    refine Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) ?_
    refine Primrec.ite ?_ (Primrec.const 1) (Primrec.const 0)
    exact Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (primrec_pow2.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 2)) (Primrec.const 1)
  exact this.of_eq fun n => (card_fdec n).symm

theorem primrec_card' {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => (fdec (f a)).card :=
  primrec_card.comp hf

/-- Inclusion of coded sets is arithmetical. -/
theorem ArithOn.fsub {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    ArithOn fun _ a => fdec (f a) ⊆ fdec (g a) := by
  have : ArithOn fun (_ : Oracle) a => ∀ i, i ∈ fdec (f a) → i ∈ fdec (g a) := by
    refine ArithOn.all (ArithOn.imp ?_ ?_)
    · exact ArithOn.fmem Primrec.snd (hf.comp Primrec.fst)
    · exact ArithOn.fmem Primrec.snd (hg.comp Primrec.fst)
  exact this.of_iff fun _ _ => Iff.rfl

/-! ## Families of options -/

/-- The family with a given code. -/
def gdec (n : ℕ) : Finset (Finset ℕ) := (fdec n).image fdec

theorem gdec_gcode (F : Finset (Finset ℕ)) : gdec (gcode F) = F := by
  rw [gdec, gcode, fdec_fcode, Finset.image_image]
  have : fdec ∘ fcode = id := funext fdec_fcode
  rw [this, Finset.image_id]

theorem mem_gdec {S : Finset ℕ} {n : ℕ} : S ∈ gdec n ↔ fcode S ∈ fdec n := by
  rw [gdec, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; rwa [fcode_fdec]
  · intro h; exact ⟨_, h, fdec_fcode S⟩

theorem mem_gdec' {s n : ℕ} : fdec s ∈ gdec n ↔ s ∈ fdec n := by
  rw [mem_gdec, fcode_fdec]

/-! ## Levels, words and the norm -/

theorem ex_eq_rec (k : ℕ) : ex k = Nat.rec 16 (fun _ e => 2 ^ e) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ex, ih]

theorem primrec_ex : Primrec ex :=
  (Primrec.nat_rec₁ 16 (primrec_pow2.comp Primrec.snd).to₂).of_eq fun k => (ex_eq_rec k).symm

theorem primrec_Nk : Primrec Nk := primrec_pow2.comp primrec_ex

theorem primrec_Nk' {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => Nk (f a) :=
  primrec_Nk.comp hf

theorem primrec_Bk : Primrec Bk :=
  primrec_pow2.comp (Primrec.nat_div.comp primrec_ex (Primrec.const 2))

theorem mem_words {k w : ℕ} : w ∈ words k ↔ w < 2 ^ Nk k := Finset.mem_range

/-- The norm, as a relation between the level, the code of the family and the value. -/
theorem wd_eq_iff (k : ℕ) (F : Finset (Finset ℕ)) (w : ℕ) : wd k F = w ↔
    ((∃ D ⊆ words k, D.card = w ∧ Miss F D) ∧ ∀ D ⊆ words k, Miss F D → w ≤ D.card) ∨
      (w = 0 ∧ ∀ D ⊆ words k, ¬ Miss F D) := by
  unfold wd wdU
  constructor
  · rintro rfl
    by_cases h : ∃ D ⊆ words k, Miss F D
    · left
      have hne : {n : ℕ | ∃ D ⊆ words k, D.card = n ∧ Miss F D}.Nonempty := by
        obtain ⟨D, hD, hm⟩ := h; exact ⟨_, D, hD, rfl, hm⟩
      obtain ⟨D, hD, hc, hm⟩ := Nat.sInf_mem hne
      exact ⟨⟨D, hD, hc, hm⟩, fun D' hD' hm' => Nat.sInf_le ⟨D', hD', rfl, hm'⟩⟩
    · right
      refine ⟨?_, fun D hD hm => h ⟨D, hD, hm⟩⟩
      have e : {n : ℕ | ∃ D ⊆ words k, D.card = n ∧ Miss F D} = ∅ :=
        Set.subset_empty_iff.mp fun n ⟨D, hD, _, hm⟩ => h ⟨D, hD, hm⟩
      rw [e, Nat.sInf_empty]
  · rintro (⟨⟨D, hD, rfl, hm⟩, hmin⟩ | ⟨rfl, h⟩)
    · exact le_antisymm (Nat.sInf_le ⟨D, hD, rfl, hm⟩)
        (le_csInf ⟨_, D, hD, rfl, hm⟩ fun n ⟨D', hD', hc, hm'⟩ => hc ▸ hmin D' hD' hm')
    · have e : {n : ℕ | ∃ D ⊆ words k, D.card = n ∧ Miss F D} = ∅ :=
        Set.subset_empty_iff.mp fun n ⟨D, hD, _, hm⟩ => h D hD hm
      rw [e, Nat.sInf_empty]

/-- `Miss` on codes. -/
theorem miss_iff (F D : ℕ) : Miss (gdec F) (fdec D) ↔ ∀ s, s ∈ fdec F → ¬ fdec D ⊆ fdec s := by
  unfold Miss
  constructor
  · intro h s hs; exact h _ (mem_gdec'.mpr hs)
  · intro h S hS
    rw [mem_gdec] at hS
    simpa [fdec_fcode] using h _ hS

theorem subset_words_iff (k D : ℕ) : fdec D ⊆ words k ↔ ∀ w, w ∈ fdec D → w < 2 ^ Nk k := by
  simp only [Finset.subset_iff, mem_words]

/-- The norm is arithmetical. -/
theorem arith_wd : ArithOn fun (_ : Oracle) (p : ℕ × ℕ × ℕ) => wd p.1 (gdec p.2.1) = p.2.2 := by
  have h : ArithOn fun (_ : Oracle) (p : ℕ × ℕ × ℕ) =>
      ((∃ D, (∀ w, w ∈ fdec D → w < 2 ^ Nk p.1) ∧ (fdec D).card = p.2.2 ∧
          ∀ s, s ∈ fdec p.2.1 → ¬ fdec D ⊆ fdec s) ∧
        ∀ D, (∀ w, w ∈ fdec D → w < 2 ^ Nk p.1) →
          (∀ s, s ∈ fdec p.2.1 → ¬ fdec D ⊆ fdec s) → p.2.2 ≤ (fdec D).card) ∨
      (p.2.2 = 0 ∧ ∀ D, (∀ w, w ∈ fdec D → w < 2 ^ Nk p.1) →
          ¬ ∀ s, s ∈ fdec p.2.1 → ¬ fdec D ⊆ fdec s) := by
    arith [ArithOn.fmem, ArithOn.fsub, primrec_card', primrec_pow2', primrec_Nk']
  refine h.of_iff fun _ p => ?_
  rw [wd_eq_iff]
  have e : ∀ D : Finset ℕ, D ⊆ words p.1 ↔ ∀ w, w ∈ fdec (fcode D) → w < 2 ^ Nk p.1 := by
    intro D; rw [fdec_fcode]; simp only [Finset.subset_iff, mem_words]
  have m : ∀ D : Finset ℕ, Miss (gdec p.2.1) D ↔
      ∀ s, s ∈ fdec p.2.1 → ¬ fdec (fcode D) ⊆ fdec s := by
    intro D; rw [← miss_iff, fdec_fcode]
  constructor
  · rintro (⟨⟨D, hD, hc, hm⟩, hmin⟩ | ⟨h0, hn⟩)
    · left
      refine ⟨⟨fdec D, (subset_words_iff _ _).mpr hD, hc, (miss_iff _ _).mpr hm⟩, ?_⟩
      intro D' hD' hm'
      have := hmin (fcode D') ((e D').mp hD') ((m D').mp hm')
      rwa [fdec_fcode] at this
    · right
      exact ⟨h0, fun D hD hm => hn (fcode D) ((e D).mp hD) ((m D).mp hm)⟩
  · rintro (⟨⟨D, hD, hc, hm⟩, hmin⟩ | ⟨h0, hn⟩)
    · left
      refine ⟨⟨fcode D, (e D).mp hD, by rw [fdec_fcode, hc], (m D).mp hm⟩, ?_⟩
      intro D' hD' hm'
      exact hmin (fdec D') ((subset_words_iff _ _).mpr hD') ((miss_iff _ _).mpr hm')
    · right
      exact ⟨h0, fun D hD hm => hn (fdec D) ((subset_words_iff _ _).mpr hD) ((miss_iff _ _).mpr hm)⟩

end E1154.CTM
