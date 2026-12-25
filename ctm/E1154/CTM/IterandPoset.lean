import Mathlib.Computability.Primrec.List
import TopologyByExample.Forcing.BoundedQSet.Formula
import TopologyByExample.Forcing.Constructible.Axioms
import TopologyByExample.Forcing.FilterMiller.Calculus
import TopologyByExample.Forcing.FiniteNorm.Definable
import TopologyByExample.Forcing.FiniteNorm.Poset
import E1154.CTM.IterandNorm

/-!
# The iterand as a poset given by one bounded formula in every model (WP2, S3)

The conditions of the paper's tree forcing (`IterandTree`, with the paper's norm `paperNorm`
from `IterandNorm`) are sets of nodes. A node is a list of option codes, and a list is numbered
by Mathlib's `Encodable` encoding, so a condition is a subset of `ω`. The order is inclusion.

Being a condition is arithmetical (`CappedNorm.isCond_iff_arith`), so it is given by one
bounded formula whose parameters are `ω`, the empty node, the full tree and the graphs of six
relations between numbered objects. The result is a `BoundedQSet.Described` poset, the input of
`Described.spec` (the iteration of length `ω₂`).

## Search record (25 Dec 2026)

Reused from topology-by-example@bc1c08a (read with `gh api`, built only in CI):
* the template is `FiniteNorm/Poset.lean` (`fkPoset`, `fkDescribed`): parameters as graphs
  (`FilterMiller.graph`, `mem_graph`, `graph_mem`), `forall_omega`, `exists_omega`,
  `PureDelta0` combinators (`Layer007`), `pairSep_mem`, `sep_mem_of_definable`;
* `PureDelta0.toDefinable2` (`Constructible/Axioms.lean`) for the definability of the order;
* the definability calculus `FilterMiller.Coded`, `Term`, `STerm`, `rdef`
  (`FilterMiller/Reals.lean`, `Calculus.lean`), `Term.primrec` and `Term.finCard`
  (`FiniteNorm/Definable.lean`), `Term.natRec`.
* Mathlib: `Denumerable (List ℕ)`, `Primrec.list_concat`, `Primrec.list_length`,
  `Primrec.list_getD`, `Primrec.nat_div`.

New here: the numbering of nodes, the terms for nodes (`Term.nodeLen`, `Term.nodeSnoc`,
`Term.nodeGet`, `Term.nodePrefix`), the terms `Term.erdosEx`, `Term.erdosBk`, `Term.erdosNk`, and
the poset `iterPoset` with its description `iterDescribed`.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TransitiveModel FilterMiller

/-! ### Nodes as numbered objects -/

/-- Nodes are numbered by Mathlib's encoding of lists. -/
instance codedList : Coded (List ℕ) where
  enc := Encodable.encode
  dec := Denumerable.ofNat (List ℕ)
  dec_enc := Denumerable.ofNat_encode
  enc_dec := Denumerable.encode_ofNat

theorem codeInj : Function.Injective FilterMiller.code := fun a b h ↦ by
  simpa using congrArg fs h

/-- The paper's norm, with options numbered by their binary codes. -/
noncomputable abbrev pNorm : CappedNorm := paperNorm FilterMiller.code codeInj

/-! ### Primitive recursive operations on numbers of nodes -/

/-- The length of the node with a given number. -/
def lenC (n : ℕ) : ℕ := (Coded.dec n : List ℕ).length

/-- Appending a letter to a node, on numbers. -/
def snocC (n : ℕ) : ℕ := Coded.enc ((Coded.dec n.unpair.1 : List ℕ) ++ [n.unpair.2])

/-- A letter of a node, on numbers. -/
def getC (n : ℕ) : ℕ := (Coded.dec n.unpair.1 : List ℕ).getD n.unpair.2 0

theorem lenC_primrec : Nat.Primrec lenC := by
  apply Primrec.nat_iff.mp
  exact Primrec.list_length.comp (Primrec.ofNat (List ℕ))

theorem snocC_primrec : Nat.Primrec snocC := by
  apply Primrec.nat_iff.mp
  exact Primrec.encode.comp (Primrec.list_concat.comp
    ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair))

theorem getC_primrec : Nat.Primrec getC := by
  apply Primrec.nat_iff.mp
  exact (Primrec.list_getD 0).comp
    ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)

theorem div2_primrec : Nat.Primrec (fun n ↦ n / 2) :=
  Primrec.nat_iff.mp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))

theorem ex_eq_rec (k : ℕ) : E1154.ex k = Nat.rec (motive := fun _ ↦ ℕ) 16 (fun _ v ↦ 2 ^ v) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 2 ^ E1154.ex k = 2 ^ Nat.rec (motive := fun _ ↦ ℕ) 16 (fun _ v ↦ 2 ^ v) k
    rw [ih]

/-! ### Terms for nodes and for the parameters of the paper -/

section Terms

variable {N : Set ZFSet.{u}} [TransitiveModel N] {t s : (ℕ → ZFSet.{u}) → List ℕ}
  {a : (ℕ → ZFSet.{u}) → ℕ}

/-- The length of a definable node is definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.nodeLen (ht : Term N t) :
    Term N (fun ρ ↦ (t ρ).length) := by
  have h := Term.primrec lenC_primrec (Term.enc ht)
  simpa [lenC] using h

/-- Appending a definable letter to a definable node is definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.nodeSnoc (ht : Term N t)
    (ha : Term N a) : Term N (fun ρ ↦ t ρ ++ [a ρ]) := by
  have h := Term.dec (α := List ℕ) (Term.primrec snocC_primrec (Term.natPair (Term.enc ht) ha))
  simpa [snocC] using h

/-- The letters of a definable node are definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.nodeGet (ht : Term N t)
    (ha : Term N a) : Term N (fun ρ ↦ (t ρ).getD (a ρ) 0) := by
  have h := Term.primrec getC_primrec (Term.natPair (Term.enc ht) ha)
  simpa [getC] using h

/-- Being an initial segment is definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.nodePrefix (ht : Term N t)
    (hs : Term N s) : DefinablePred N (fun ρ ↦ t ρ <+: s ρ) := by
  have h : DefinablePred N (fun ρ ↦ (t ρ).length ≤ (s ρ).length ∧
      ∀ i : ℕ, i < (t ρ).length → (t ρ).getD i 0 = (s ρ).getD i 0) := by
    rdef [Term.nodeLen, Term.nodeGet, ht, hs]
  exact h.of_iff fun ρ _ ↦ CappedNorm.prefix_iff_getD.symm

/-- Subtracting one is definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.natPred (ha : Term N a) :
    Term N (fun ρ ↦ a ρ - 1) := by
  have h := Term.primrec Nat.Primrec.pred ha
  simpa [Nat.pred_eq_sub_one] using h

/-- The exponents `ex k` of the paper are definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.erdosEx (ha : Term N a) :
    Term N (fun ρ ↦ E1154.ex (a ρ)) := by
  have h := Term.natRec (N := N) (β := ℕ) (b := fun _ ↦ 16) (s := fun _ q _ ↦ 2 ^ q) (.const 16)
    (.pow (.const 2) (.ofDef (.var 1))) ha
  convert h using 2 with ρ
  exact ex_eq_rec (a ρ)

/-- The sizes `B_k` of the paper are definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.erdosBk (ha : Term N a) :
    Term N (fun ρ ↦ E1154.Bk (a ρ)) := by
  show Term N (fun ρ ↦ 2 ^ (E1154.ex (a ρ) / 2))
  exact Term.pow (.const 2) (Term.primrec div2_primrec (Term.erdosEx ha))

/-- The lengths `N_k` of the paper are definable. -/
theorem _root_.TopologyByExample.Forcing.FilterMiller.Term.erdosNk (ha : Term N a) :
    Term N (fun ρ ↦ E1154.Nk (a ρ)) := by
  show Term N (fun ρ ↦ 2 ^ E1154.ex (a ρ))
  exact Term.pow (.const 2) (Term.erdosEx ha)

end Terms

/-! ### The relations used as parameters -/

/-- `s` is an initial segment of `t`. -/
def IsPre (s t : List ℕ) : Prop := s <+: t

/-- `t` is a one-step extension of `s`. -/
def IsChild (s t : List ℕ) : Prop := ∃ o : ℕ, t = s ++ [o]

/-- The node `s` has length at least `K`. -/
def LongGe (K : ℕ) (s : List ℕ) : Prop := K ≤ s.length

/-- The pair `e` starts with the node `s`. -/
def IsFst (s : List ℕ) (e : List ℕ × Finset ℕ) : Prop := e.1 = s

/-- The set `e.2` is a family of options at the node `e.1` of norm at least `n`. -/
def NorGe (n : ℕ) (e : List ℕ × Finset ℕ) : Prop :=
  e.2 ⊆ pNorm.opts e.1.length ∧ n ≤ pNorm.nor e.1.length e.2

/-- The node `t` extends `e.1` by a member of `e.2`. -/
def IsKid (e : List ℕ × Finset ℕ) (t : List ℕ) : Prop := ∃ o ∈ e.2, t = e.1 ++ [o]

/-- Options of level `k` in arithmetic form. -/
def OptArith (k m : ℕ) : Prop :=
  (∀ a, a ∈ fs m → a < 2 ^ E1154.Nk k) ∧ (fs m).card ≤ 2 ^ E1154.Bk k

/-- `NorGe` in arithmetic form. -/
def NorArith (n : ℕ) (e : List ℕ × Finset ℕ) : Prop :=
  (∀ m, m ∈ e.2 → OptArith e.1.length m) ∧ n * n ≤ E1154.Bk e.1.length ∧
    ∀ D : Finset ℕ, (∀ a, a ∈ D → a < 2 ^ E1154.Nk e.1.length) →
      (∀ m, m ∈ e.2 → OptArith e.1.length m → ¬ D ⊆ fs m) →
        2 ^ ((n - 1) * E1154.Bk e.1.length) ≤ D.card ^ n

/-- Membership in the full tree in arithmetic form. -/
def FullArith (s : List ℕ) : Prop := ∀ i, i < s.length → OptArith i (s.getD i 0)

theorem mem_pNorm_opts {k m : ℕ} : m ∈ pNorm.opts k ↔ OptArith k m :=
  (mem_paperOpts_iff FilterMiller.code codeInj fs fs_code code_fs).trans mem_allOpts_iff

theorem mem_full_iff_arith {s : List ℕ} : s ∈ pNorm.Full ↔ FullArith s := by
  rw [CappedNorm.mem_full_iff_getD]
  exact forall₂_congr fun i _ ↦ mem_pNorm_opts

theorem norGe_iff {n : ℕ} {e : List ℕ × Finset ℕ} : NorGe n e ↔ NorArith n e := by
  have hn := le_paperNor_iff FilterMiller.code codeInj fs fs_code code_fs
    (k := e.1.length) (n := n) (F := e.2)
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨h1, h2⟩ := hn.mp h
    exact ⟨fun m hm ↦ mem_pNorm_opts.mp (hs hm), h1,
      fun D hD hm ↦ h2 D hD fun m hm' ho ↦ hm m hm' (mem_allOpts_iff.mp ho)⟩
  · rintro ⟨hs, h1, h2⟩
    exact ⟨fun m hm ↦ mem_pNorm_opts.mpr (hs m hm),
      hn.mpr ⟨h1, fun D hD hm ↦ h2 D hD fun m hm' ho ↦ hm m hm' (mem_allOpts_iff.mpr ho)⟩⟩

/-! ### The parameters and the formula -/

/-- The parameters of the formula, at the places left free by `BoundedQSet.assign`. -/
noncomputable def iPar : ℕ → ZFSet.{u}
  | 2 => ZFSet.omega
  | 3 => en ([] : List ℕ)
  | 4 => st pNorm.Full
  | 5 => graph IsPre
  | 6 => graph IsChild
  | 7 => graph LongGe
  | 8 => graph IsFst
  | 11 => graph NorGe
  | 12 => graph IsKid
  | _ => ∅

/-- The set `x` codes a condition, for the parameters given by the environment. -/
def iCondOn (ρ : ℕ → ZFSet.{u}) (x : ZFSet.{u}) : Prop :=
  (∀ y ∈ x, y ∈ ρ 4) ∧ ρ 3 ∈ x ∧
  (∀ y ∈ x, ∀ z ∈ ρ 2, ZFSet.pair z y ∈ ρ 5 → z ∈ x) ∧
  (∀ y ∈ x, ∃ z ∈ x, ZFSet.pair y z ∈ ρ 6) ∧
  ∀ n ∈ ρ 2, ∃ K ∈ ρ 2, ∀ y ∈ x, ZFSet.pair K y ∈ ρ 7 →
    ∃ e ∈ ρ 2, ZFSet.pair y e ∈ ρ 8 ∧ ZFSet.pair n e ∈ ρ 11 ∧
      ∀ z ∈ ρ 2, ZFSet.pair e z ∈ ρ 12 → z ∈ x

/-- The first variable is a stronger condition than the second one. -/
def iOrderOn (ρ : ℕ → ZFSet.{u}) : Prop :=
  iCondOn ρ (ρ 0) ∧ iCondOn ρ (ρ 1) ∧ ρ 0 ⊆ ρ 1

open PureDelta0 in
theorem iCondOn_pure (i : ℕ) : PureDelta0 (fun ρ : ℕ → ZFSet.{u} ↦ iCondOn ρ (ρ i)) := by
  refine .and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))
  · exact ball i (PureDelta0.mem 0 5)
  · exact PureDelta0.mem 3 i
  · exact ball i (ball 3 ((pair_mem 0 1 7).imp (PureDelta0.mem 0 (i + 2))))
  · exact ball i (bex (i + 1) (pair_mem 1 0 8))
  · exact ball 2 (bex 3 (ball (i + 2) ((pair_mem 1 0 10).imp (bex 5 ((pair_mem 1 0 12).and
      ((pair_mem 3 0 15).and (ball 6 ((pair_mem 1 0 17).imp (PureDelta0.mem 0 (i + 5))))))))))

open PureDelta0 in
theorem iOrderOn_pure : PureDelta0 (iOrderOn.{u}) :=
  .and (iCondOn_pure 0) (.and (iCondOn_pure 1) (PureDelta0.subset 0 1))

/-- The environment with two given sets and the parameters. -/
noncomputable def iEnv (σ τ : ZFSet.{u}) : ℕ → ZFSet.{u} := BoundedQSet.assign iPar ∅ ∅ σ τ

/-- The bookkeeping sets are not used in the formula. -/
theorem iOrderOn_assign (c g σ τ : ZFSet.{u}) :
    iOrderOn (BoundedQSet.assign iPar c g σ τ) ↔ iOrderOn (iEnv σ τ) := Iff.rfl

/-! ### The meaning of the formula -/

section Meaning

variable {α : Type} [Coded α]

theorem ball_st_iff {T : Set α} {P : ZFSet.{u} → Prop} :
    (∀ y ∈ (st T : ZFSet.{u}), P y) ↔ ∀ a ∈ T, P (en a) :=
  ⟨fun h a ha ↦ h _ (en_mem_st.mpr ha), fun h y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_st.mp hy
    exact h a ha⟩

theorem bex_st_iff {T : Set α} {P : ZFSet.{u} → Prop} :
    (∃ y ∈ (st T : ZFSet.{u}), P y) ↔ ∃ a ∈ T, P (en a) :=
  ⟨fun ⟨y, hy, h⟩ ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_st.mp hy
    exact ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨_, en_mem_st.mpr ha, h⟩⟩

theorem st_rd_eq {x : ZFSet.{u}} (hx : x ⊆ ZFSet.omega) : st (rd α x) = x := by
  refine ZFSet.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_st.mp hy
    exact ha
  · refine mem_st.mpr ⟨de α y, ?_, (en_de (hx hy)).symm⟩
    show en (de α y) ∈ x
    rw [en_de (hx hy)]
    exact hy

theorem st_subset_st_iff {U T : Set α} : (st U : ZFSet.{u}) ⊆ st T ↔ U ⊆ T :=
  ⟨fun h a ha ↦ en_mem_st.mp (h (en_mem_st.mpr ha)), fun h y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_st.mp hy
    exact en_mem_st.mpr (h ha)⟩

theorem eq_of_st_eq {U T : Set α} (h : (st U : ZFSet.{u}) = st T) : U = T := by
  have := congrArg (rd α) h
  simpa using this

end Meaning

theorem iCondOn_st {σ τ : ZFSet.{u}} (T : Set (List ℕ)) :
    iCondOn (iEnv σ τ) (st T) ↔ pNorm.IsCond T := by
  rw [CappedNorm.isCond_iff_arith]
  have h1 : (∀ y ∈ (st T : ZFSet.{u}), y ∈ (st pNorm.Full : ZFSet.{u})) ↔
      ∀ s ∈ T, s ∈ pNorm.Full := by
    rw [ball_st_iff]
    exact forall₂_congr fun s _ ↦ en_mem_st
  have h2 : (en ([] : List ℕ) : ZFSet.{u}) ∈ (st T : ZFSet.{u}) ↔ ([] : List ℕ) ∈ T := en_mem_st
  have h3 : (∀ y ∈ (st T : ZFSet.{u}), ∀ z ∈ (ZFSet.omega : ZFSet.{u}),
      ZFSet.pair z y ∈ (graph IsPre : ZFSet.{u}) → z ∈ (st T : ZFSet.{u})) ↔
      ∀ t ∈ T, ∀ s : List ℕ, s <+: t → s ∈ T := by
    rw [ball_st_iff]
    refine forall₂_congr fun t _ ↦ ?_
    rw [forall_omega (α := List ℕ)]
    simp only [mem_graph, en_mem_st, IsPre]
  have h4 : (∀ y ∈ (st T : ZFSet.{u}), ∃ z ∈ (st T : ZFSet.{u}),
      ZFSet.pair y z ∈ (graph IsChild : ZFSet.{u})) ↔
      ∀ s ∈ T, ∃ t ∈ T, ∃ o, t = s ++ [o] := by
    rw [ball_st_iff]
    refine forall₂_congr fun s _ ↦ ?_
    rw [bex_st_iff]
    simp only [mem_graph, IsChild]
  have h5 : (∀ n ∈ (ZFSet.omega : ZFSet.{u}), ∃ K ∈ (ZFSet.omega : ZFSet.{u}),
      ∀ y ∈ (st T : ZFSet.{u}), ZFSet.pair K y ∈ (graph LongGe : ZFSet.{u}) →
        ∃ e ∈ (ZFSet.omega : ZFSet.{u}), ZFSet.pair y e ∈ (graph IsFst : ZFSet.{u}) ∧
          ZFSet.pair n e ∈ (graph NorGe : ZFSet.{u}) ∧
            ∀ z ∈ (ZFSet.omega : ZFSet.{u}), ZFSet.pair e z ∈ (graph IsKid : ZFSet.{u}) →
              z ∈ (st T : ZFSet.{u})) ↔
      ∀ n, ∃ K, ∀ s ∈ T, K ≤ s.length → ∃ F : Finset ℕ,
        (F ⊆ pNorm.opts s.length ∧ n ≤ pNorm.nor s.length F) ∧
          ∀ t, (∃ o ∈ F, t = s ++ [o]) → t ∈ T := by
    rw [forall_omega (α := ℕ)]
    refine forall_congr' fun n ↦ ?_
    rw [exists_omega (α := ℕ)]
    refine exists_congr fun K ↦ ?_
    rw [ball_st_iff]
    refine forall₂_congr fun s _ ↦ ?_
    rw [exists_omega (α := List ℕ × Finset ℕ)]
    simp only [forall_omega (α := List ℕ), mem_graph, en_mem_st]
    refine imp_congr (Iff.rfl : LongGe K s ↔ K ≤ s.length) ⟨?_, ?_⟩
    · rintro ⟨⟨s', F⟩, he, hN, hK⟩
      obtain rfl : s' = s := he
      exact ⟨F, hN, hK⟩
    · rintro ⟨F, hN, hK⟩
      exact ⟨(s, F), rfl, hN, hK⟩
  exact and_congr h1 (and_congr h2 (and_congr h3 (and_congr h4 h5)))

theorem iCondOn_subset {σ τ x : ZFSet.{u}} (h : iCondOn (iEnv σ τ) x) : x ⊆ ZFSet.omega :=
  fun _ hz ↦ st_subset _ (h.1 _ hz)

theorem iOrderOn_st (U T : Set (List ℕ)) :
    iOrderOn (iEnv (st U) (st T : ZFSet.{u})) ↔ pNorm.IsCond U ∧ pNorm.IsCond T ∧ U ⊆ T :=
  and_congr (iCondOn_st U) (and_congr (iCondOn_st T) st_subset_st_iff)

/-! ### Definability -/

section Definable

variable {N : Set ZFSet.{u}} [TransitiveModel N]

theorem real_full : Real N pNorm.Full := by
  have h : DefinablePred N (fun ρ ↦ FullArith (de (List ℕ) (ρ 0))) := by
    unfold FullArith OptArith
    rdef [Term.nodeLen, Term.nodeGet, Term.finCard, Term.erdosNk, Term.erdosBk]
  exact STerm.real (h.of_iff fun ρ _ ↦ mem_full_iff_arith.symm)

/-- The parameters belong to the model. -/
theorem iPar_mem (n : ℕ) : iPar.{u} n ∈ N := by
  have h5 : graph.{u} IsPre ∈ N := graph_mem (by unfold IsPre; rdef [Term.nodePrefix])
  have h6 : graph.{u} IsChild ∈ N := graph_mem (by unfold IsChild; rdef [Term.nodeSnoc])
  have h7 : graph.{u} LongGe ∈ N := graph_mem (by unfold LongGe; rdef [Term.nodeLen])
  have h8 : graph.{u} IsFst ∈ N := graph_mem (by unfold IsFst; rdef)
  have h11 : graph.{u} NorGe ∈ N := by
    have h : DefinablePred N (fun ρ ↦ NorArith (de ℕ (ρ 0)) (de (List ℕ × Finset ℕ) (ρ 1))) := by
      unfold NorArith OptArith
      rdef [Term.nodeLen, Term.finCard, Term.erdosNk, Term.erdosBk, Term.natPred]
    exact graph_mem (h.of_iff fun ρ _ ↦ norGe_iff.symm)
  have h12 : graph.{u} IsKid ∈ N := graph_mem (by unfold IsKid; rdef [Term.nodeSnoc])
  unfold iPar
  split
  exacts [omega_mem, trans omega_mem (en_mem_omega _), real_full, h5, h6, h7, h8, h11, h12,
    empty_mem _]

/-- The order between codes is definable. -/
theorem definable_iOrder : Definable2 N (fun x y ↦ iOrderOn (iEnv x y)) := by
  have hl : ∀ p ∈ [iPar 2, iPar 3, iPar 4, iPar 5, iPar 6, iPar 7, iPar 8, iPar 9, iPar 10,
      iPar 11, iPar 12], p ∈ N := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact iPar_mem _
  exact DefinablePred.of_iff (iOrderOn_pure.toDefinable2 _ hl) fun ρ _ ↦ Iff.rfl

end Definable

/-! ### The poset -/

variable {N : Set ZFSet.{u}} [TransitiveModel N] {x y : ZFSet.{u}}

variable (N) in
/-- The conditions belonging to a transitive model. -/
noncomputable def iterP : ZFSet.{u} :=
  ZFSet.sep (fun x ↦ iOrderOn (iEnv x x)) (powersetIn N ZFSet.omega)

/-- The members of the poset are the codes of conditions in the model. -/
theorem mem_iterP : x ∈ iterP N ↔ ∃ T, Real N T ∧ pNorm.IsCond T ∧ x = st T := by
  rw [iterP, ZFSet.mem_sep, mem_powersetIn omega_mem]
  constructor
  · rintro ⟨⟨hx, hxω⟩, h⟩
    obtain ⟨T, rfl⟩ : ∃ T : Set (List ℕ), x = st T := ⟨_, (st_rd_eq (α := List ℕ) hxω).symm⟩
    exact ⟨T, hx, ((iOrderOn_st T T).mp h).1, rfl⟩
  · rintro ⟨T, hT, hc, rfl⟩
    exact ⟨⟨hT, st_subset T⟩, (iOrderOn_st T T).mpr ⟨hc, hc, subset_rfl⟩⟩

/-- The set of conditions belongs to the model. -/
theorem iterP_mem : iterP N ∈ N := by
  have h : DefinablePred N (fun ρ ↦ iOrderOn (iEnv (ρ 0) (ρ 0))) := by
    have := definable_iOrder (N := N)
    zfdef [this]
  exact sep_mem_of_definable (h.of_iff fun _ _ ↦ Iff.rfl) (powersetIn_mem omega_mem)

variable (N) in
/-- The order of the conditions belonging to a transitive model. -/
noncomputable def iterLe : ZFSet.{u} :=
  ZFSet.pairSep (fun x y ↦ iOrderOn (iEnv x y)) (iterP N) (iterP N)

/-- The order of the poset in terms of the coded conditions. -/
theorem mem_iterLe : ZFSet.pair x y ∈ iterLe N ↔ ∃ U T, Real N U ∧ Real N T ∧ pNorm.IsCond U ∧
    pNorm.IsCond T ∧ x = st U ∧ y = st T ∧ U ⊆ T := by
  rw [iterLe, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', hx, y', hy, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨U, hU, hUc, rfl⟩ := mem_iterP.mp hx
    obtain ⟨T, hT, hTc, rfl⟩ := mem_iterP.mp hy
    exact ⟨U, T, hU, hT, hUc, hTc, rfl, rfl, ((iOrderOn_st U T).mp h).2.2⟩
  · rintro ⟨U, T, hU, hT, hUc, hTc, rfl, rfl, h⟩
    exact ⟨_, mem_iterP.mpr ⟨U, hU, hUc, rfl⟩, _, mem_iterP.mpr ⟨T, hT, hTc, rfl⟩, rfl,
      (iOrderOn_st U T).mpr ⟨hUc, hTc, h⟩⟩

/-- The order of the poset is given by `iOrderOn`. -/
theorem pair_mem_iterLe_iff (hx : x ∈ N) (hy : y ∈ N) :
    ZFSet.pair x y ∈ iterLe N ↔ iOrderOn (iEnv x y) := by
  rw [iterLe, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x', -, y', -, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact h
  · intro h
    have hP {z : ZFSet.{u}} (hz : z ∈ N) (hc : iCondOn (iEnv x y) z) : z ∈ iterP N := by
      rw [iterP, ZFSet.mem_sep, mem_powersetIn omega_mem]
      exact ⟨⟨hz, iCondOn_subset hc⟩, hc, hc, subset_rfl⟩
    exact ⟨x, hP hx h.1, y, hP hy h.2.1, rfl, h⟩

theorem real_of_mem_iterP {T : Set (List ℕ)} (h : st T ∈ iterP N) : Real N T := by
  obtain ⟨T', hT', -, he⟩ := mem_iterP.mp h
  rwa [eq_of_st_eq he]

variable (N) in
/-- The paper's tree forcing in a transitive model. -/
noncomputable def iterPoset : ForcingPoset N where
  P := iterP N
  le := iterLe N
  one := st pNorm.Full
  P_mem := iterP_mem
  le_mem := pairSep_mem definable_iOrder iterP_mem iterP_mem
  one_mem := real_full
  one_mem_P := mem_iterP.mpr ⟨_, real_full, CappedNorm.isCond_full, rfl⟩
  le_subset := fun _ h ↦ by
    obtain ⟨x, hx, y, hy, rfl, -⟩ := ZFSet.mem_pairSep.mp h
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  le_refl := fun x hx ↦ by
    obtain ⟨T, hT, hc, rfl⟩ := mem_iterP.mp hx
    exact mem_iterLe.mpr ⟨T, T, hT, hT, hc, hc, rfl, rfl, subset_rfl⟩
  le_trans := fun x y z h h' ↦ by
    obtain ⟨U, T, hU, hT, hUc, hTc, rfl, rfl, hUT⟩ := mem_iterLe.mp h
    obtain ⟨T', R, -, hR, -, hRc, he, rfl, hTR⟩ := mem_iterLe.mp h'
    obtain rfl := eq_of_st_eq he
    exact mem_iterLe.mpr ⟨U, R, hU, hR, hUc, hRc, rfl, rfl, hUT.trans hTR⟩
  le_one := fun x hx ↦ by
    obtain ⟨T, hT, hc, rfl⟩ := mem_iterP.mp hx
    exact mem_iterLe.mpr ⟨T, _, hT, real_full, hc, CappedNorm.isCond_full, rfl, rfl, hc.1.full⟩

/-- The members of the poset are the codes of conditions in the model. -/
theorem mem_iterPoset_P : x ∈ (iterPoset N).P ↔ ∃ T, Real N T ∧ pNorm.IsCond T ∧ x = st T :=
  mem_iterP

/-- The order of the poset is inclusion of trees. -/
theorem iterPoset_le_st {U T : Set (List ℕ)} :
    (iterPoset N).Le (st U) (st T) ↔
      Real N U ∧ Real N T ∧ pNorm.IsCond U ∧ pNorm.IsCond T ∧ U ⊆ T := by
  change ZFSet.pair _ _ ∈ iterLe N ↔ _
  rw [mem_iterLe]
  constructor
  · rintro ⟨U', T', hU, hT, hUc, hTc, he, he', h⟩
    obtain rfl := eq_of_st_eq he
    obtain rfl := eq_of_st_eq he'
    exact ⟨hU, hT, hUc, hTc, h⟩
  · rintro ⟨hU, hT, hUc, hTc, h⟩
    exact ⟨U, T, hU, hT, hUc, hTc, rfl, rfl, h⟩

/-- The paper's tree forcing is given by one formula in all models. -/
noncomputable def iterDescribed (M : Set ZFSet.{u}) [TransitiveModel M] :
    BoundedQSet.Described M where
  form := fun _ ρ ↦ iOrderOn ρ
  par := iPar
  X := ZFSet.omega
  one := st pNorm.Full
  pure := iOrderOn_pure.toPureFormula
  par_mem := iPar_mem
  X_mem := omega_mem
  one_mem := real_full
  one_subset := st_subset _
  poset := fun N _ _ _ _ _ _ ↦ iterPoset N
  poset_one := fun _ _ _ _ _ _ _ ↦ rfl
  poset_subset := fun _ _ _ _ _ _ _ x hx ↦ by
    obtain ⟨T, -, -, rfl⟩ := mem_iterP.mp hx
    exact st_subset T
  form_iff := fun _ _ _ c g _ _ σ hσ τ hτ ↦
    (iOrderOn_assign c g σ τ).trans (pair_mem_iterLe_iff hσ hτ).symm

end E1154.CTM.Iterand
