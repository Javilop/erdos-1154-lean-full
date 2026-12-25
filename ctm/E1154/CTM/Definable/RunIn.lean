import Mathlib
import E1154.CTM.Definable.ArithBridge
import E1154.CTM.CodedStep
import E1154.CTM.RealsArith
import E1154.CTM.DimensionIn

/-!
# The run of the process inside a transitive model (WP5)

The coded step of the run (`CodedStep`) is uniformly arithmetical. With WP1's bridge, extended
here to oracles given by set terms (`arith_definable_sterm`), the step relation of the run is
definable over a transitive model `N` (`definable_relZ`). Internal dependent choice
(topology-by-example `exists_sequence_of_definable`) then gives a sequence of `N` whose terms are
the packed codes of the states of the ambient run (`exists_run_seq`), provided the process
selects its parameters with a selector `F ∈ N` on the subsets of `Y` coded in `N` (`selOf`,
`exists_selFn`, `selOf_mem`). The code of the whole run is then a real of `N`
(`real_runCode`).

Search record (25 Dec 2026): topology-by-example `Internal.DependentChoice`
(`exists_sequence_of_definable`), `Internal.Selector` (`exists_selector_of_definable`),
`FilterMiller` (`Term`, `STerm`, `ex_coded`, `zfdef`), WP1 `ArithBridge` (the induction of
`arith_definable_gen`, generalised here from variables to set terms), WP1 `RealsArith`
(`rd_realCode`, `pair_mem_flat`, `rd_st_flat`), WP1 `DimensionIn` (the selector pattern). The
rest is new.
-/

universe u

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller

namespace ForcingToolkit.CTM

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- **Arithmetical relations at oracles given by set terms are definable.** -/
theorem arith_definable_sterm {R : E1154.CTM.Oracle → ℕ → Prop} (h : E1154.CTM.Arith R) :
    ∀ (S : ℕ → (ℕ → ZFSet.{u}) → Set ℕ), (∀ i, STerm N (S i)) →
      ∀ {t : (ℕ → ZFSet.{u}) → ℕ}, Term N t →
        DefinablePred N (fun ρ => R (fun i => S i ρ) (t ρ)) := by
  induction h with
  | @prim p hp =>
    intro S hS t ht
    classical
    have hF : Nat.Primrec (fun n => if p n then 1 else 0) :=
      Primrec.nat_iff.mp (Primrec.ite hp (Primrec.const 1) (Primrec.const 0))
    refine ((Term.primrec hF ht).eq (Term.const 1)).of_iff fun ρ _ => ?_
    by_cases hpt : p (t ρ) <;> simp [hpt]
  | @mem i f hf =>
    intro S hS t ht
    exact Term.mem (Term.primrec (Primrec.nat_iff.mp hf) ht) (hS i)
  | not _ ih =>
    intro S hS t ht
    exact (ih S hS ht).not
  | and _ _ ih ih' =>
    intro S hS t ht
    exact (ih S hS ht).and (ih' S hS ht)
  | @ex R _ ih =>
    intro S hS t ht
    exact ex_coded (P := fun m ρ => R (fun i => S i ρ) (Nat.pair (t ρ) m))
      (ih (fun i ρ => S i (fun n => ρ (n + 1))) (fun i => (hS i).shift)
        (Term.natPair ht.shift (Term.ofDef (.var 0))))
  | @comp R f _ hf ih =>
    intro S hS t ht
    exact ih S hS (Term.primrec (Primrec.nat_iff.mp hf) ht)
  | congr _ e ih =>
    intro S hS t ht
    exact (ih S hS ht).of_iff fun ρ _ => e _ _

end ForcingToolkit.CTM

namespace E1154.CTM

open ForcingToolkit.CTM E1154

noncomputable section

/-! ## Oracles from codes of WP1 -/

/-- The code of a real of WP1 is a dyadic cut oracle. -/
theorem isCutCode_rd_realCode (x : ℝ) : IsCutCode (rd ℕ (realCode.{u} x)) x := by
  intro a b n
  rw [rd_realCode, pair_mem_flat]
  rfl

/-- The graph of a line code of WP1 is the line graph oracle. -/
theorem lineGraph_oracle (c : LineCode) (n ia ib : ℕ) :
    Nat.pair n (Nat.pair ia ib) ∈ rd ℕ (st.{u} (lineGraph c)) ↔ ((ia : ℤ) - ib) ∈ c n := by
  rw [rd_st_flat, pair_mem_flat]
  rfl

section Index

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ)

/-- The order of the index pulled back along `ι`. -/
def ordSet : Set ℕ := {n | ∃ i i' : I, n = Nat.pair (ι i) (ι i') ∧ i < i'}

/-- The range of `ι`. -/
def rngSet : Set ℕ := {m | ∃ i : I, ι i = m}

theorem mem_rngSet (m : ℕ) : m ∈ rngSet ι ↔ ∃ i : I, ι i = m := Iff.rfl

theorem pair_mem_ordSet (i i' : I) : Nat.pair (ι i) (ι i') ∈ ordSet ι ↔ i < i' := by
  constructor
  · rintro ⟨j, j', h, hj⟩
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
    rwa [ι.injective h1, ι.injective h2]
  · exact fun h => ⟨i, i', rfl, h⟩

end Index

/-! ## The oracles of the tests inside the model -/

/-- The oracles of the tests: the packed state `x`, the coordinates `a`, `b` of the parameter,
and the fixed reals (digit code, line graph, order, range). -/
def orcZ (Dg Ln Od Rg x a b : ZFSet.{u}) : Oracle
  | 0 => rd ℕ x
  | 1 => rd ℕ Dg
  | 2 => rd ℕ a
  | 3 => rd ℕ b
  | 4 => rd ℕ Ln
  | 5 => rd ℕ Od
  | _ => rd ℕ Rg

variable {N : Set ZFSet.{u}} [TransitiveModel N]

theorem sterm_orcZ {Dg Ln Od Rg : ZFSet.{u}} (hDg : Dg ∈ N) (hLn : Ln ∈ N) (hOd : Od ∈ N)
    (hRg : Rg ∈ N) {tx ta tb : (ℕ → ZFSet.{u}) → ZFSet.{u}} (hx : DefTerm N tx)
    (ha : DefTerm N ta) (hb : DefTerm N tb) (i : ℕ) :
    STerm N (fun ρ => orcZ Dg Ln Od Rg (tx ρ) (ta ρ) (tb ρ) i) := by
  match i with
  | 0 => exact STerm.ofDef hx
  | 1 => exact STerm.ofDef (.const hDg)
  | 2 => exact STerm.ofDef ha
  | 3 => exact STerm.ofDef hb
  | 4 => exact STerm.ofDef (.const hLn)
  | 5 => exact STerm.ofDef (.const hOd)
  | _ + 6 => exact STerm.ofDef (.const hRg)

/-- The data of the run inside the model. -/
structure RunData where
  E : ExcData
  i₀ : ℕ
  ℓ0 : ℕ
  Dg : ZFSet.{u}
  Ln : ZFSet.{u}
  Od : ZFSet.{u}
  Rg : ZFSet.{u}
  C : ZFSet.{u}
  F : ZFSet.{u}

/-- The data are in the model and the numeric data are primitive recursive. -/
structure RunData.OK (N : Set ZFSet.{u}) (Δ : RunData.{u}) : Prop where
  prim : Δ.E.Prim
  Dg : Δ.Dg ∈ N
  Ln : Δ.Ln ∈ N
  Od : Δ.Od ∈ N
  Rg : Δ.Rg ∈ N
  C : Δ.C ∈ N
  F : Δ.F ∈ N

/-- The success test inside the model, at time `k`, state `x`, parameter `w`. -/
def SucZ (N : Set ZFSet.{u}) (Δ : RunData.{u}) (k x w : ZFSet.{u}) : Prop :=
  ∃ a ∈ N, ∃ b ∈ N, w = ZFSet.pair a b ∧
    SucC Δ.E Δ.i₀ (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg x a b) (Δ.ℓ0 + (Nat.unpair (de ℕ k)).1)

/-- Membership of the number `n` in the next state, inside the model. -/
def StepZ (N : Set ZFSet.{u}) (Δ : RunData.{u}) (k x n : ZFSet.{u}) : Prop :=
  ∃ S ∈ N, S ⊆ Δ.C ∧ (∀ w ∈ Δ.C, w ∈ S ↔ SucZ N Δ k x w) ∧
    ((∃ z ∈ N, ZFSet.pair S z ∈ Δ.F ∧ z ∈ S ∧ ∃ a ∈ N, ∃ b ∈ N, z = ZFSet.pair a b ∧
      NextC Δ.E.toHitData Δ.i₀ (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg x a b)
        (Δ.ℓ0 + (Nat.unpair (de ℕ k)).1) (de ℕ n)) ∨
     (S = ∅ ∧ n ∈ x))

/-- The step relation of the run inside the model. -/
def RelZ (N : Set ZFSet.{u}) (Δ : RunData.{u}) (k x y : ZFSet.{u}) : Prop :=
  ∀ n ∈ ZFSet.omega, n ∈ y ↔ StepZ N Δ k x n

theorem primrec_vis (ℓ0 : ℕ) : Nat.Primrec fun n => ℓ0 + (Nat.unpair n).1 :=
  Primrec.nat_iff.mp (Primrec.nat_add.comp (Primrec.const ℓ0) (Primrec.fst.comp Primrec.unpair))

theorem definable_sucZ {Δ : RunData.{u}} (hΔ : Δ.OK N) : Definable3 N (SucZ N Δ) := by
  have hS : DefinablePred N (fun ρ => SucC Δ.E Δ.i₀ (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 3) (ρ 1) (ρ 0))
      (Δ.ℓ0 + (Nat.unpair (de ℕ (ρ 2))).1)) :=
    have ht : Term N (fun ρ => Δ.ℓ0 + (Nat.unpair (de ℕ (ρ 2))).1) :=
      Term.primrec (F := fun n => Δ.ℓ0 + (Nat.unpair n).1) (primrec_vis Δ.ℓ0)
        (Term.ofDef (.var 2))
    arith_definable_sterm (arith_sucC hΔ.prim Δ.i₀).toArith
      (fun i ρ => orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 3) (ρ 1) (ρ 0) i)
      (sterm_orcZ hΔ.Dg hΔ.Ln hΔ.Od hΔ.Rg (.var 3) (.var 1) (.var 0)) ht
  unfold Definable3 SucZ
  zfdef [hS]

theorem definable_stepZ {Δ : RunData.{u}} (hΔ : Δ.OK N) : Definable3 N (StepZ N Δ) := by
  have hC := hΔ.C
  have hF := hΔ.F
  have hsuc := definable_sucZ hΔ
  have hN : DefinablePred N (fun ρ => NextC Δ.E.toHitData Δ.i₀
      (orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 5) (ρ 1) (ρ 0)) (Δ.ℓ0 + (Nat.unpair (de ℕ (ρ 4))).1)
      (de ℕ (ρ 6))) :=
    have ht : Term N (fun ρ => Δ.ℓ0 + (Nat.unpair (de ℕ (ρ 4))).1) :=
      Term.primrec (F := fun n => Δ.ℓ0 + (Nat.unpair n).1) (primrec_vis Δ.ℓ0)
        (Term.ofDef (.var 4))
    (arith_definable_sterm (ArithOn.toArith₂ (arith_nextC hΔ.prim.hit Δ.i₀))
      (fun i ρ => orcZ Δ.Dg Δ.Ln Δ.Od Δ.Rg (ρ 5) (ρ 1) (ρ 0) i)
      (sterm_orcZ hΔ.Dg hΔ.Ln hΔ.Od hΔ.Rg (.var 5) (.var 1) (.var 0))
      (Term.natPair ht (Term.ofDef (.var 6)))).of_iff fun ρ _ => by simp only [Nat.unpair_pair]
  unfold Definable3 StepZ
  zfdef [hsuc, hN]

theorem definable_relZ {Δ : RunData.{u}} (hΔ : Δ.OK N) : Definable3 N (RelZ N Δ) := by
  have hstep := definable_stepZ hΔ
  unfold Definable3 RelZ
  zfdef [hstep]

/-! ## The selector -/

/-- The point coded by a set, or `0`. -/
def decode2 (z : ZFSet.{u}) : ℝ × ℝ := by
  classical exact if h : ∃ p, z = planeCode.{u} p then h.choose else 0

@[simp] theorem decode2_planeCode (p : ℝ × ℝ) : decode2 (planeCode.{u} p) = p := by
  have h : ∃ q, planeCode.{u} p = planeCode q := ⟨p, rfl⟩
  rw [decode2, dif_pos h]
  exact (planeCode_injective h.choose_spec).symm

/-- The selector given by a function `F` on the subsets of a set of codes: on a set of points
whose code is in `N`, the point coded by the value of `F`; elsewhere a point by choice. -/
def selOf (N : Set ZFSet.{u}) (F : ZFSet.{u}) (S : Set (ℝ × ℝ)) : ℝ × ℝ := by
  classical exact if codeSet2.{u} S ∈ N then decode2 (apply F (codeSet2.{u} S))
    else if h : S.Nonempty then h.some else 0

/-- `F ∈ N` selects an element of every nonempty subset of `C` in `N`. -/
structure SelFn (N : Set ZFSet.{u}) [TransitiveModel N] (C F : ZFSet.{u}) : Prop where
  memC : C ∈ N
  mem : F ∈ N
  func : ZFSet.IsFunc (TransitiveModel.powersetIn N C) (insert ∅ C) F
  sel : ∀ S ∈ TransitiveModel.powersetIn N C, S ≠ ∅ → apply F S ∈ S

theorem exists_mem_of_ne_empty {S : ZFSet.{u}} (h : S ≠ ∅) : ∃ b, b ∈ S := by
  by_contra hc
  exact h ((ZFSet.eq_empty S).mpr (not_exists.mp hc))

theorem exists_selFn {C : ZFSet.{u}} (hC : C ∈ N) : ∃ F, SelFn N C F := by
  have hP : Definable2 N (fun S b => b ∈ S ∨ S = ∅) := by zfdef
  obtain ⟨F, hF, hfun, hsel⟩ := exists_selector_of_definable (TransitiveModel.powersetIn_mem hC)
    (TransitiveModel.insert_mem (TransitiveModel.empty_mem N) hC) hP (fun S hS => by
      by_cases h : S = ∅
      · exact ⟨∅, ZFSet.mem_insert_iff.mpr (Or.inl rfl), Or.inr h⟩
      · obtain ⟨b, hb⟩ := exists_mem_of_ne_empty h
        exact ⟨b, ZFSet.mem_insert_iff.mpr
          (Or.inr (((TransitiveModel.mem_powersetIn hC).mp hS).2 hb)), Or.inl hb⟩)
  exact ⟨F, ⟨hC, hF, hfun, fun S hS hne => Or.resolve_right (hsel S hS) hne⟩⟩

theorem codeSet2_mono {S Y : Set (ℝ × ℝ)} (h : S ⊆ Y) : codeSet2.{u} S ⊆ codeSet2.{u} Y :=
  fun z hz => by
    obtain ⟨p, hp, rfl⟩ := mem_codeSet2.mp hz
    exact planeCode_mem_codeSet2.mpr (h hp)

theorem codeSet2_ne_empty {S : Set (ℝ × ℝ)} (h : S.Nonempty) : codeSet2.{u} S ≠ ∅ := by
  obtain ⟨p, hp⟩ := h
  intro he
  have hm : planeCode.{u} p ∈ codeSet2.{u} S := planeCode_mem_codeSet2.mpr hp
  rw [he] at hm
  exact ZFSet.notMem_empty _ hm

/-- The value of the selector on a set of points coded in `N`. -/
theorem selOf_eq {C F : ZFSet.{u}} {S : Set (ℝ × ℝ)} (hF : SelFn N C F) (hSN : codeSet2.{u} S ∈ N)
    (hSC : codeSet2.{u} S ⊆ C) (hS : S.Nonempty) :
    selOf N F S ∈ S ∧ apply F (codeSet2.{u} S) = planeCode.{u} (selOf N F S) := by
  have hP : codeSet2.{u} S ∈ TransitiveModel.powersetIn N C :=
    (TransitiveModel.mem_powersetIn hF.memC).mpr ⟨hSN, hSC⟩
  obtain ⟨p, hp, hpe⟩ := mem_codeSet2.mp (hF.sel _ hP (codeSet2_ne_empty hS))
  have he : selOf N F S = p := by
    unfold selOf
    rw [if_pos hSN, hpe, decode2_planeCode]
  rw [he]
  exact ⟨hp, hpe⟩

theorem selOf_mem {Y : Set (ℝ × ℝ)} {F : ZFSet.{u}} (hF : SelFn N (codeSet2.{u} Y) F) :
    ∀ S ⊆ Y, S.Nonempty → selOf N F S ∈ S := by
  intro S hSY hS
  by_cases hSN : codeSet2.{u} S ∈ N
  · exact (selOf_eq hF hSN (codeSet2_mono hSY) hS).1
  · unfold selOf
    rw [if_neg hSN, dif_pos hS]
    exact hS.some_mem

/-! ## The run inside the model -/

section Run

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

/-- The oracles of a setup at the packed state `x` and the coordinates `a`, `b`. -/
abbrev orcP (P : Setup I) (x a b : ZFSet.{u}) : Oracle :=
  orcZ (st.{u} (digitCode ι P.R)) (st.{u} (lineGraph P.c)) (st.{u} (ordSet ι))
    (st.{u} (rngSet ι)) x a b

/-- The run data of a setup. -/
def runData (P : Setup I) (E : ExcData) (ℓ0 : ℕ) (F : ZFSet.{u}) : RunData.{u} where
  E := E
  i₀ := ι P.i₀
  ℓ0 := ℓ0
  Dg := st.{u} (digitCode ι P.R)
  Ln := st.{u} (lineGraph P.c)
  Od := st.{u} (ordSet ι)
  Rg := st.{u} (rngSet ι)
  C := codeSet2.{u} P.Y
  F := F

/-- The hypotheses of the run inside `N`: the data are coded in `N`, the numeric data are
primitive recursive and agree with the setup, and the setup selects with `selOf N F`. -/
structure RunHyp (N : Set ZFSet.{u}) [TransitiveModel N] (P : Setup I) (E : ExcData)
    (F : ZFSet.{u}) : Prop where
  prim : E.Prim
  agrees : E.Agrees P
  hT : Real N (rowCode ι P.T)
  hR : Real N (digitCode ι P.R)
  hc : LineCodeIn N P.c
  ord : Real N (ordSet ι)
  rng : Real N (rngSet ι)
  hY : Set2In N P.Y
  hF : SelFn N (codeSet2.{u} P.Y) F
  hsel : P.sel = selOf N F

variable {ι}

theorem RunHyp.ok {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F) (ℓ0 : ℕ) :
    (runData ι P E ℓ0 F).OK N :=
  ⟨h.prim, h.hR, h.hc, h.ord, h.rng, h.hY, h.hF.mem⟩

variable (ι)

theorem oracleOK_orcP (P : Setup I) (s : Setup.St I) (p : ℝ × ℝ) :
    OracleOK ι P s p (orcP ι P (st.{u} (stCode ι s)) (realCode.{u} p.1) (realCode.{u} p.2)) where
  h0 := by
    show rd ℕ (st.{u} (stCode ι s)) = _
    exact rd_st _
  h1 := by
    show rd ℕ (st.{u} (digitCode ι P.R)) = _
    exact rd_st _
  h2 := isCutCode_rd_realCode p.1
  h3 := isCutCode_rd_realCode p.2
  h4 := fun n ia ib => lineGraph_oracle P.c n ia ib
  h5 := fun i i' => by
    show Nat.pair (ι i) (ι i') ∈ rd ℕ (st.{u} (ordSet ι)) ↔ i < i'
    rw [rd_st]
    exact pair_mem_ordSet ι i i'
  h6 := fun m => by
    show m ∈ rd ℕ (st.{u} (rngSet ι)) ↔ _
    rw [rd_st, mem_rngSet]

theorem de_zfNat (t : ℕ) : de ℕ (zfNat.{u} t) = t := by
  show Coded.dec (nt (zfNat.{u} t)) = t
  rw [nt_zfNat]
  rfl

variable {ι}

theorem sucZ_planeCode {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F)
    (ℓ0 : ℕ) (s : Setup.St I) (t : ℕ) {p : ℝ × ℝ} (hp : p ∈ P.Y) :
    SucZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) (planeCode p) ↔
      p ∉ P.Exc (Setup.vis ℓ0 t) ((s.lst (Setup.vis ℓ0 t)).map Prod.fst) ∧
        ¬ P.AvoidStart s.tab (Setup.vis ℓ0 t) p := by
  have hm := h.hY.fst_mem hp
  unfold SucZ
  rw [de_zfNat]
  constructor
  · rintro ⟨a, -, b, -, he, hs⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact (sucC_iff P h.agrees (oracleOK_orcP ι P s p) _).mp hs
  · intro hs
    exact ⟨_, hm.1, _, hm.2, rfl, (sucC_iff P h.agrees (oracleOK_orcP ι P s p) _).mpr hs⟩

theorem codeSet2_candidates {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F)
    (ℓ0 : ℕ) (s : Setup.St I) (t : ℕ) (hx : st.{u} (stCode ι s) ∈ N) :
    codeSet2.{u} (P.candidates ℓ0 s t) ∈ N ∧ codeSet2.{u} (P.candidates ℓ0 s t) ⊆ codeSet2.{u} P.Y ∧
      ∀ S ∈ N, S ⊆ codeSet2.{u} P.Y → (∀ w ∈ codeSet2.{u} P.Y,
        w ∈ S ↔ SucZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) w) →
        S = codeSet2.{u} (P.candidates ℓ0 s t) := by
  have hsub : codeSet2.{u} (P.candidates ℓ0 s t) ⊆ codeSet2.{u} P.Y :=
    codeSet2_mono fun y hy => hy.1
  have hiff : ∀ w ∈ codeSet2.{u} P.Y, w ∈ codeSet2.{u} (P.candidates ℓ0 s t) ↔
      SucZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) w := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_codeSet2.mp hw
    rw [planeCode_mem_codeSet2, sucZ_planeCode h ℓ0 s t hp]
    exact ⟨fun h' => h'.2, fun h' => ⟨hp, h'⟩⟩
  have hkN : zfNat.{u} t ∈ N := TransitiveModel.trans TransitiveModel.omega_mem (zfNat_mem_omega t)
  have hD : Definable1 N (fun w => SucZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) w) :=
    Definable3.app (definable_sucZ (h.ok ℓ0)) (.const hkN) (.const hx) (.var 0)
  have hsep := TransitiveModel.sep_mem_of_definable hD h.hY
  have heq : ZFSet.sep (fun w => SucZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) w)
      (codeSet2.{u} P.Y) = codeSet2.{u} (P.candidates ℓ0 s t) := by
    refine ZFSet.ext fun w => ?_
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hw, hs⟩
      exact (hiff w hw).mpr hs
    · intro hw
      exact ⟨hsub hw, (hiff w (hsub hw)).mp hw⟩
  refine ⟨heq ▸ hsep, hsub, fun S _ hS hSiff => ?_⟩
  refine ZFSet.ext fun w => ?_
  constructor
  · intro hw
    exact (hiff w (hS hw)).mpr ((hSiff w (hS hw)).mp hw)
  · intro hw
    exact (hSiff w (hsub hw)).mpr ((hiff w (hsub hw)).mp hw)

theorem stepZ_iff {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F) (ℓ0 : ℕ)
    (s : Setup.St I) (t : ℕ) (hx : st.{u} (stCode ι s) ∈ N) {n : ZFSet.{u}}
    (hn : n ∈ ZFSet.omega) :
    StepZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) n ↔
      de ℕ n ∈ stCode ι (P.step ℓ0 s t) := by
  obtain ⟨hS0N, hS0sub, huniq⟩ := codeSet2_candidates h ℓ0 s t hx
  have hmemst : n ∈ st.{u} (stCode ι s) ↔ de ℕ n ∈ stCode ι s := by
    rw [st, ZFSet.mem_sep]
    exact and_iff_right hn
  have key : StepZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) n ↔
      ((∃ z ∈ N, ZFSet.pair (codeSet2.{u} (P.candidates ℓ0 s t)) z ∈ F ∧
          z ∈ codeSet2.{u} (P.candidates ℓ0 s t) ∧ ∃ a ∈ N, ∃ b ∈ N, z = ZFSet.pair a b ∧
          NextC E.toHitData (ι P.i₀) (orcP ι P (st.{u} (stCode ι s)) a b) (Setup.vis ℓ0 t)
            (de ℕ n)) ∨
        (codeSet2.{u} (P.candidates ℓ0 s t) = ∅ ∧ n ∈ st.{u} (stCode ι s))) := by
    unfold StepZ
    rw [de_zfNat]
    constructor
    · rintro ⟨S, hSN, hSsub, hSiff, hrest⟩
      obtain rfl := huniq S hSN hSsub hSiff
      exact hrest
    · intro hrest
      have hiff : ∀ w ∈ codeSet2.{u} P.Y, w ∈ codeSet2.{u} (P.candidates ℓ0 s t) ↔
          SucZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) w := by
        intro w hw
        obtain ⟨p, hp, rfl⟩ := mem_codeSet2.mp hw
        rw [planeCode_mem_codeSet2, sucZ_planeCode h ℓ0 s t hp]
        exact ⟨fun h' => h'.2, fun h' => ⟨hp, h'⟩⟩
      exact ⟨_, hS0N, hS0sub, hiff, hrest⟩
  rw [key]
  by_cases hc : P.Cond ℓ0 s t
  · have hstep : P.step ℓ0 s t = ⟨P.thin s.tab (Setup.vis ℓ0 t) (P.pick ℓ0 s t),
        Setup.newLst s.lst (Setup.vis ℓ0 t) (P.pick ℓ0 s t, t)⟩ := by
      rw [Setup.step, if_pos hc]
    have hne : (P.candidates ℓ0 s t).Nonempty := by
      obtain ⟨y, hy, h1, h2⟩ := hc
      exact ⟨y, hy, h1, h2⟩
    have hpk : P.pick ℓ0 s t = selOf N F (P.candidates ℓ0 s t) := by
      show P.sel _ = _
      rw [h.hsel]
    obtain ⟨hpmem, hFS⟩ := selOf_eq h.hF hS0N hS0sub hne
    rw [← hpk] at hpmem hFS
    have hfn := isFunction_of_isFunc h.hF.func
    rw [hstep]
    constructor
    · rintro (⟨z, -, hz, -, a, -, b, -, rfl, hN⟩ | ⟨he, -⟩)
      · have hab : ZFSet.pair a b = planeCode.{u} (P.pick ℓ0 s t) := by
          rw [← hFS]
          exact (apply_eq_of_mem hfn hz).symm
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hab
        exact (nextC_iff P h.agrees (oracleOK_orcP ι P s _) _ t _).mp hN
      · exact absurd he (codeSet2_ne_empty hne)
    · intro hmem
      have hYm := h.hY.fst_mem hpmem.1
      have hdom : codeSet2.{u} (P.candidates ℓ0 s t) ∈ dom F := by
        rw [dom_eq_of_isFunc h.hF.func]
        exact (TransitiveModel.mem_powersetIn h.hY).mpr ⟨hS0N, hS0sub⟩
      refine Or.inl ⟨planeCode.{u} (P.pick ℓ0 s t),
        TransitiveModel.trans h.hY (planeCode_mem_codeSet2.mpr hpmem.1), ?_,
        planeCode_mem_codeSet2.mpr hpmem, realCode.{u} (P.pick ℓ0 s t).1, hYm.1,
        realCode.{u} (P.pick ℓ0 s t).2, hYm.2, rfl,
        (nextC_iff P h.agrees (oracleOK_orcP ι P s _) _ t _).mpr hmem⟩
      rw [← hFS]
      exact pair_apply_mem hfn hdom
  · have hstep : P.step ℓ0 s t = s := by
      rw [Setup.step, if_neg hc]
    have he : codeSet2.{u} (P.candidates ℓ0 s t) = ∅ := by
      refine (ZFSet.eq_empty _).mpr fun z hz => ?_
      obtain ⟨p, hp, -⟩ := mem_codeSet2.mp hz
      exact hc ⟨p, hp.1, hp.2⟩
    rw [hstep, ← hmemst]
    constructor
    · rintro (⟨z, -, -, hz, -⟩ | ⟨-, hm⟩)
      · rw [he] at hz
        exact absurd hz (ZFSet.notMem_empty _)
      · exact hm
    · intro hm
      exact Or.inr ⟨he, hm⟩

theorem relZ_eq {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F) (ℓ0 : ℕ)
    (s : Setup.St I) (t : ℕ) (hx : st.{u} (stCode ι s) ∈ N) {y : ZFSet.{u}}
    (hy : y ⊆ ZFSet.omega)
    (hR : RelZ N (runData ι P E ℓ0 F) (zfNat t) (st.{u} (stCode ι s)) y) :
    y = st.{u} (stCode ι (P.step ℓ0 s t)) := by
  refine ZFSet.ext fun n => ?_
  rw [st, ZFSet.mem_sep]
  constructor
  · intro hn
    have hno := hy hn
    exact ⟨hno, (stepZ_iff h ℓ0 s t hx hno).mp ((hR n hno).mp hn)⟩
  · rintro ⟨hno, hs⟩
    exact (hR n hno).mpr ((stepZ_iff h ℓ0 s t hx hno).mpr hs)

/-- **The run inside the model**: a sequence of `N` whose terms are the packed codes of the
states of the run. -/
theorem exists_run_seq {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F)
    (ℓ0 : ℕ) : ∃ f ∈ N, ZFSet.IsFunc ZFSet.omega (TransitiveModel.powersetIn N ZFSet.omega) f ∧
      ∀ t, apply f (zfNat t) = st.{u} (stCode ι (P.run ℓ0 t)) := by
  have hΔ := h.ok ℓ0
  have hω : ZFSet.omega.{u} ∈ N := TransitiveModel.omega_mem
  have hA := TransitiveModel.powersetIn_mem hω
  have h0 : st.{u} (stCode ι (P.run ℓ0 0)) ∈ N := by
    have hr := arith_real (N := N) arith_initC.toArith (O := fun _ => rowCode ι P.T)
      (fun _ => h.hT)
    have he : {n | InitC (fun _ => rowCode ι P.T) n} = stCode ι (P.run ℓ0 0) :=
      Set.ext fun n => initC_iff ι P.T (O := fun _ => rowCode ι P.T) rfl n
    show Real N (stCode ι (P.run ℓ0 0))
    rw [← he]
    exact hr
  have ha : st.{u} (stCode ι (P.run ℓ0 0)) ∈ TransitiveModel.powersetIn N ZFSet.omega :=
    (TransitiveModel.mem_powersetIn hω).mpr ⟨h0, st_subset _⟩
  obtain ⟨f, hfN, hf, hf0, hfR⟩ := exists_sequence_of_definable hA ha (definable_relZ hΔ)
    (fun k hk x hx => by
      have hxN := ((TransitiveModel.mem_powersetIn hω).mp hx).1
      have hkN : k ∈ N := TransitiveModel.trans hω hk
      have hD : Definable1 N (fun n => StepZ N (runData ι P E ℓ0 F) k x n) :=
        Definable3.app (definable_stepZ hΔ) (.const hkN) (.const hxN) (.var 0)
      refine ⟨ZFSet.sep (fun n => StepZ N (runData ι P E ℓ0 F) k x n) ZFSet.omega,
        (TransitiveModel.mem_powersetIn hω).mpr
          ⟨TransitiveModel.sep_mem_of_definable hD hω, ZFSet.sep_subset⟩, fun n hn => ?_⟩
      rw [ZFSet.mem_sep]
      exact and_iff_right hn)
  refine ⟨f, hfN, hf, fun t => ?_⟩
  induction t with
  | zero => exact hf0
  | succ t ih =>
    have hk : zfNat.{u} t ∈ ZFSet.omega := zfNat_mem_omega t
    have hR := hfR _ hk
    rw [ih] at hR
    have hx : st.{u} (stCode ι (P.run ℓ0 t)) ∈ N := by
      have := ((TransitiveModel.mem_powersetIn hω).mp (apply_mem_codomain hf hk)).1
      rwa [ih] at this
    have hy := ((TransitiveModel.mem_powersetIn hω).mp
      (apply_mem_codomain hf (zfNat_mem_omega (t + 1)))).2
    exact relZ_eq h ℓ0 _ t hx hy hR

variable (ι)

/-- The code of the run: the packed state at time `t` in column `t`. -/
def runCode (P : Setup I) (ℓ0 : ℕ) : Set ℕ := tagS fun t => stCode ι (P.run ℓ0 t)

variable {ι}

/-- **The code of the run is a real of the model.** -/
theorem real_runCode {P : Setup I} {E : ExcData} {F : ZFSet.{u}} (h : RunHyp ι N P E F)
    (ℓ0 : ℕ) : Real N (runCode ι P ℓ0) := by
  obtain ⟨f, hfN, hf, hft⟩ := exists_run_seq h ℓ0
  have hω : ZFSet.omega.{u} ∈ N := TransitiveModel.omega_mem
  have hseq := sterm_apply_seq hfN (TransitiveModel.powersetIn_mem hω) hf
  have h1 : Nat.Primrec fun n => (Nat.unpair n).1 :=
    Primrec.nat_iff.mp (Primrec.fst.comp Primrec.unpair)
  have h2 : Nat.Primrec fun n => (Nat.unpair n).2 :=
    Primrec.nat_iff.mp (Primrec.snd.comp Primrec.unpair)
  have t0 : Term N (fun ρ => de ℕ (ρ 0)) := Term.ofDef (.var 0)
  have t1 : Term N (fun ρ => (Nat.unpair (de ℕ (ρ 1))).1) :=
    Term.primrec (F := fun n => (Nat.unpair n).1) h1 (Term.ofDef (.var 1))
  have t2 : Term N (fun ρ => (Nat.unpair (de ℕ (ρ 1))).2) :=
    Term.primrec (F := fun n => (Nat.unpair n).2) h2 (Term.ofDef (.var 1))
  have hP : DefinablePred N (fun ρ => de ℕ (ρ 0) = (Nat.unpair (de ℕ (ρ 1))).1 ∧
      (Nat.unpair (de ℕ (ρ 1))).2 ∈ rd ℕ (apply f (zfNat (de ℕ (ρ 0))))) :=
    (t0.eq t1).and (Term.mem t2 hseq)
  have hT : STerm N (fun _ => runCode ι P ℓ0) := by
    refine (ex_coded (P := fun a ρ => a = (Nat.unpair (de ℕ (ρ 0))).1 ∧
      (Nat.unpair (de ℕ (ρ 0))).2 ∈ rd ℕ (apply f (zfNat a))) hP).of_iff fun ρ _ => ?_
    constructor
    · rintro ⟨a, rfl, ha⟩
      rw [hft, rd_st] at ha
      exact ha
    · intro hm
      refine ⟨_, rfl, ?_⟩
      rw [hft, rd_st]
      exact hm
  exact STerm.real hT

end Run

end

end E1154.CTM
