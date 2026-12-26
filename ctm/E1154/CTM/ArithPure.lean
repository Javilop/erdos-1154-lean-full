import E1154.CTM.Definable.ArithBridge
import TopologyByExample.Forcing.Layer007
import TopologyByExample.Forcing.FilterMiller.Calculus

/-!
# Arithmetical relations as uniform bounded formulas (WP3b, for separation names)

WP1's bridge (`Definable/ArithBridge.lean`) shows that a relation `E1154.CTM.Arith R` is
definable over every transitive model, by a formula chosen for each model. Under forcing one needs
more: one parameter-free bounded formula (`PureDelta0` of topology-by-example), the same in every
transitive class, because `exists_sepName` (`SepName.lean`) evaluates the formula in the generic
extensions. This file gives that formula, with one fixed ground parameter.

Over `ω`, given as a variable, every number quantifier is bounded (`∃ m ∈ ω`). What is not bounded
is the computation of the primitive recursive functions of the matrix. They are read from the
ground parameter `arithParam`, the set of triples `((c, n), m)` of numerals with
`m ∈ Nat.Partrec.Code.eval c n` (the graph of the universal partial recursive function); every
primitive recursive function has a code (`exists_code_primrec`). The parameter is in every
transitive model (`arithParam_mem`, through `arith_definable_gen`: the universal relation is
`Σ₁`, `univRel_arith`).

* `arith_pure`: for `Arith R` there is a `PureDelta0` formula `Φ` with
  `Φ ρ ↔ R (fun i => rd ℕ (ρ (i + 3))) n` whenever `ρ 0 = ω`, `ρ 1 = arithParam` and
  `ρ 2 = zfNat n`; the oracle `i` is read from any set `ρ (i + 3)`.
* `arithOn_pure`: the same for `ArithOn R` on a `Primcodable` type (`ρ 2 = zfNat (encode a)`).
* `arith_pure_mem`: the number is any member of `ω` at `ρ 2`
  (`Φ ρ ↔ ∃ n, ρ 2 = zfNat n ∧ R _ n`).
* `primrec_pure`: graphs of primitive recursive functions.

The number quantifier of `Arith.ex` (`∃ m, R (Nat.pair n m)`) is handled without pairing:
it is `∃ p ∈ ω, (Nat.unpair p).1 = n ∧ R p`, so only unary functions are read from the parameter.

Search record (26 Dec 2026): topology-by-example@bc1c08a `Layer007` (`PureDelta0` and its
combinators `bex`, `isPair`, `isNat`, `reindex`, `pair_mem`), `FilterMiller.Calculus` (`Term`,
`Term.natPair`: definability per model, not uniform), `Layer004` (`pairSep_mem`, `prod_mem`); no
universal function or code parameter in topology-by-example (no use of `Nat.Partrec.Code`). Mathlib
`d747d52` `Computability/PartrecCode.lean` (`exists_code`, `evaln`, `evaln_complete`,
`primrec_evaln`). This repository: WP1 `ArithBridge` (`arith_definable_gen`), WP3 `FinalSyntax`
(uniform `Σ₁` arithmetic through recursion records; here `Δ₀` with a parameter instead),
WP2/WP3b `TailDefinable`/`TailCone` (the de Bruijn conventions of `pure_exPair`). `gh search code
--language lean` "PureDelta0 Partrec", "Delta0 universal partial recursive ZFSet": nothing.
-/

universe u

namespace ForcingToolkit.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller

/-! ### The ground parameter -/

namespace ArithPure

/-- The graph of the universal partial recursive function: `m ∈ eval c n`, the code `c` given by
its number. -/
def UnivRel (c n m : ℕ) : Prop :=
  m ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n

end ArithPure

open ArithPure

/-- **The ground parameter**: the triples `((c, n), m)` of numerals with `m ∈ eval c n`. -/
noncomputable def arithParam : ZFSet.{u} :=
  ZFSet.pairSep (fun a y => ∃ c ∈ (ZFSet.omega : ZFSet.{u}), ∃ x ∈ (ZFSet.omega : ZFSet.{u}),
      a = ZFSet.pair c x ∧ UnivRel (de ℕ c) (de ℕ x) (de ℕ y))
    (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega

namespace ArithPure

theorem de_numeral (t : ℕ) : de ℕ (zfNat.{u} t) = t := by
  show Coded.dec (nt (zfNat.{u} t)) = t
  rw [nt_zfNat]
  rfl

/-- Membership in the parameter. -/
theorem pair_mem_arithParam {c n m : ℕ} :
    ZFSet.pair (ZFSet.pair (zfNat c) (zfNat n)) (zfNat m) ∈ arithParam.{u} ↔ UnivRel c n m := by
  unfold arithParam
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a, -, b, -, he, c', -, x', -, rfl, h⟩
    obtain ⟨h1, rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h1
    simpa only [de_numeral] using h
  · intro h
    refine ⟨ZFSet.pair (zfNat c) (zfNat n), ZFSet.mem_prod.mpr ⟨zfNat c, zfNat_mem_omega c,
      zfNat n, zfNat_mem_omega n, rfl⟩, zfNat m, zfNat_mem_omega m, rfl, zfNat c,
      zfNat_mem_omega c, zfNat n, zfNat_mem_omega n, rfl, ?_⟩
    simpa only [de_numeral] using h

/-- Every primitive recursive function has a code. -/
theorem exists_code_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : Nat.Partrec.Code, ∀ n, Nat.Partrec.Code.eval c n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf.to_comp)
  exact ⟨c, fun n => congrFun hc n⟩

/-- The universal relation is arithmetical (it is `Σ₁`, through `evaln`). -/
theorem univRel_arith : E1154.CTM.Arith fun _ j =>
    UnivRel j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2 := by
  have h1 : Primrec fun q : ℕ => q.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec fun q : ℕ => q.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hc : Primrec fun q : ℕ => Denumerable.ofNat Nat.Partrec.Code q.unpair.1.unpair.1 :=
    (Primrec.ofNat Nat.Partrec.Code).comp (h1.comp h1)
  have hn : Primrec fun q : ℕ => q.unpair.1.unpair.2.unpair.1 := h1.comp (h2.comp h1)
  have hm : Primrec fun q : ℕ => q.unpair.1.unpair.2.unpair.2 := h2.comp (h2.comp h1)
  have hev : Primrec fun q : ℕ => Nat.Partrec.Code.evaln q.unpair.2
      (Denumerable.ofNat Nat.Partrec.Code q.unpair.1.unpair.1) q.unpair.1.unpair.2.unpair.1 :=
    Nat.Partrec.Code.primrec_evaln.comp ((h2.pair hc).pair hn)
  have hp : PrimrecPred fun q : ℕ => Nat.Partrec.Code.evaln q.unpair.2
      (Denumerable.ofNat Nat.Partrec.Code q.unpair.1.unpair.1) q.unpair.1.unpair.2.unpair.1 =
        some q.unpair.1.unpair.2.unpair.2 :=
    Primrec.eq.comp hev (Primrec.option_some.comp hm)
  refine E1154.CTM.Arith.congr (E1154.CTM.Arith.ex (E1154.CTM.Arith.prim hp)) fun _ j => ?_
  simp only [Nat.unpair_pair, UnivRel, Nat.Partrec.Code.evaln_complete, Option.mem_def]

/-! ### Reading values from the parameter by bounded formulas -/

/-- `((c, x), y) ∈ U`, the numeral `c` found in `w` (meant to be `ω`). -/
def ValD (w U : ZFSet.{u}) (c : ℕ) (x y : ZFSet.{u}) : Prop :=
  ∃ z ∈ w, z = zfNat c ∧ ZFSet.pair (ZFSet.pair z x) y ∈ U

/-- `((ρ i, ρ j), ρ k) ∈ ρ l` is bounded. -/
theorem pure_pair2_mem (i j k l : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{u} => ZFSet.pair (ZFSet.pair (ρ i) (ρ j)) (ρ k) ∈ ρ l) := by
  refine (PureDelta0.bex l (PureDelta0.bex 0 (PureDelta0.bex 0
    ((PureDelta0.isPair (i + 3) (j + 3) 0).and (PureDelta0.isPair 0 (k + 3) 2))))).of_iff
    fun ρ => ⟨?_, fun h => ?_⟩
  · rintro ⟨w, hw, s, -, a, -, ha, hwa⟩
    have ha' : a = ZFSet.pair (ρ i) (ρ j) := ha
    have hw' : w = ZFSet.pair a (ρ k) := hwa
    rw [← ha', ← hw']
    exact hw
  · exact ⟨_, h, {ZFSet.pair (ρ i) (ρ j), ρ k}, ZFSet.mem_pair.mpr (Or.inr rfl),
      ZFSet.pair (ρ i) (ρ j), ZFSet.mem_pair.mpr (Or.inl rfl), rfl, rfl⟩

theorem valD_pure (w a c i j : ℕ) :
    PureDelta0 (fun ρ : ℕ → ZFSet.{u} => ValD (ρ w) (ρ a) c (ρ i) (ρ j)) :=
  (PureDelta0.bex w ((PureDelta0.isNat c 0).and
    (pure_pair2_mem 0 (i + 1) (j + 1) (a + 1)))).of_iff fun _ => Iff.rfl

/-- On numerals, `ValD` with the parameter is the graph of the function with code `c`. -/
theorem valD_iff {c : Nat.Partrec.Code} {f : ℕ → ℕ}
    (hc : ∀ n, Nat.Partrec.Code.eval c n = Part.some (f n)) (n m : ℕ) :
    ValD ZFSet.omega arithParam.{u} (Encodable.encode c) (zfNat n) (zfNat m) ↔ m = f n := by
  have e : UnivRel (Encodable.encode c) n m ↔ m = f n := by
    simp only [UnivRel, Denumerable.ofNat_encode, hc, Part.mem_some_iff]
  constructor
  · rintro ⟨z, -, rfl, h⟩
    exact e.mp (pair_mem_arithParam.mp h)
  · intro h
    exact ⟨zfNat (Encodable.encode c), zfNat_mem_omega _, rfl, pair_mem_arithParam.mpr (e.mpr h)⟩

/-- The value of the function with code `c` at a numeral, as a bounded quantifier over `ω`. -/
theorem exists_valD_iff {c : Nat.Partrec.Code} {f : ℕ → ℕ}
    (hc : ∀ n, Nat.Partrec.Code.eval c n = Part.some (f n)) (n : ℕ) (Q : ZFSet.{u} → Prop) :
    (∃ y ∈ (ZFSet.omega : ZFSet.{u}),
      ValD ZFSet.omega arithParam.{u} (Encodable.encode c) (zfNat n) y ∧ Q y) ↔
      Q (zfNat (f n)) := by
  constructor
  · rintro ⟨y, hy, hv, hq⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hy
    rw [valD_iff hc] at hv
    rw [← hv]
    exact hq
  · intro hq
    exact ⟨_, zfNat_mem_omega _, (valD_iff hc n (f n)).mpr rfl, hq⟩

/-- Moves a new first variable to the slot of the number: `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`,
`k + 3 ↦ k + 4`. -/
def slotMap : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | k + 3 => k + 4

end ArithPure

/-! ### The uniform formulas -/

/-- **Arithmetical relations are uniformly bounded**: one parameter-free `Δ₀` formula, with `ω`
at `ρ 0`, the ground parameter `arithParam` at `ρ 1`, the number at `ρ 2` and the oracle `i` read
from `ρ (i + 3)`. -/
theorem arith_pure {R : E1154.CTM.Oracle → ℕ → Prop} (h : E1154.CTM.Arith R) :
    ∃ Φ : (ℕ → ZFSet.{u}) → Prop, PureDelta0 Φ ∧ ∀ ρ : ℕ → ZFSet.{u},
      ρ 0 = ZFSet.omega → ρ 1 = arithParam.{u} → ∀ n : ℕ, ρ 2 = zfNat n →
        (Φ ρ ↔ R (fun i => rd ℕ (ρ (i + 3))) n) := by
  induction h with
  | @prim p hp =>
    classical
    obtain ⟨c, hc⟩ := exists_code_primrec (Primrec.ite hp (Primrec.const 1) (Primrec.const 0))
    refine ⟨fun ρ => ∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) y ∧ y = zfNat 1,
      (PureDelta0.bex 0 ((valD_pure 1 2 (Encodable.encode c) 3 0).and
        (PureDelta0.isNat 1 0))).of_iff fun _ => Iff.rfl, fun ρ h0 h1 n h2 => ?_⟩
    show (∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) y ∧ y = zfNat 1) ↔ p n
    rw [h0, h1, h2]
    refine (exists_valD_iff hc n (fun y => y = zfNat.{u} 1)).trans ?_
    show zfNat (if p n then 1 else 0) = zfNat 1 ↔ p n
    rw [zfNat_injective.eq_iff]
    by_cases hpn : p n <;> simp [hpn]
  | @mem i f hf =>
    obtain ⟨c, hc⟩ := exists_code_primrec hf
    refine ⟨fun ρ => ∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) y ∧ y ∈ ρ (i + 3),
      (PureDelta0.bex 0 ((valD_pure 1 2 (Encodable.encode c) 3 0).and
        (PureDelta0.mem 0 (i + 4)))).of_iff fun _ => Iff.rfl, fun ρ h0 h1 n h2 => ?_⟩
    show (∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) y ∧ y ∈ ρ (i + 3)) ↔
      f n ∈ rd ℕ (ρ (i + 3))
    rw [h0, h1, h2]
    exact exists_valD_iff hc n (fun y => y ∈ ρ (i + 3))
  | not _ ih =>
    obtain ⟨Φ, hΦ, hsem⟩ := ih
    exact ⟨fun ρ => ¬ Φ ρ, hΦ.not, fun ρ h0 h1 n h2 => not_congr (hsem ρ h0 h1 n h2)⟩
  | and _ _ ih ih' =>
    obtain ⟨Φ, hΦ, hsem⟩ := ih
    obtain ⟨Ψ, hΨ, hsem'⟩ := ih'
    exact ⟨fun ρ => Φ ρ ∧ Ψ ρ, hΦ.and hΨ, fun ρ h0 h1 n h2 =>
      and_congr (hsem ρ h0 h1 n h2) (hsem' ρ h0 h1 n h2)⟩
  | @ex R _ ih =>
    obtain ⟨Φ, hΦ, hsem⟩ := ih
    obtain ⟨c, hc⟩ := exists_code_primrec (Primrec.fst.comp Primrec.unpair)
    refine ⟨fun ρ => ∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) y (ρ 2) ∧
        Φ (envCons y ρ ∘ slotMap),
      (PureDelta0.bex 0 ((valD_pure 1 2 (Encodable.encode c) 0 3).and
        (hΦ.reindex slotMap))).of_iff fun _ => Iff.rfl, fun ρ h0 h1 n h2 => ?_⟩
    have key : ∀ k : ℕ, Φ (envCons (zfNat k) ρ ∘ slotMap) ↔ R (fun i => rd ℕ (ρ (i + 3))) k := by
      intro k
      have e : (fun i => rd ℕ ((envCons (zfNat k) ρ ∘ slotMap) (i + 3))) =
          fun i => rd ℕ (ρ (i + 3)) := by
        funext i
        first | rfl | simp [slotMap]
      have hk := hsem (envCons (zfNat k) ρ ∘ slotMap) h0 h1 k rfl
      rwa [e] at hk
    show (∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) y (ρ 2) ∧
        Φ (envCons y ρ ∘ slotMap)) ↔ ∃ m, R (fun i => rd ℕ (ρ (i + 3))) (Nat.pair n m)
    rw [h0, h1, h2]
    constructor
    · rintro ⟨y, hy, hv, hΦy⟩
      obtain ⟨k, rfl⟩ := mem_omega_iff.mp hy
      rw [valD_iff hc] at hv
      refine ⟨k.unpair.2, ?_⟩
      have hk : Nat.pair n k.unpair.2 = k := by
        rw [hv]
        exact Nat.pair_unpair k
      rw [hk]
      exact (key k).mp hΦy
    · rintro ⟨m, hm⟩
      refine ⟨zfNat (Nat.pair n m), zfNat_mem_omega _, (valD_iff hc _ _).mpr ?_, (key _).mpr hm⟩
      simp
  | @comp R f _ hf ih =>
    obtain ⟨Φ, hΦ, hsem⟩ := ih
    obtain ⟨c, hc⟩ := exists_code_primrec hf
    refine ⟨fun ρ => ∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) y ∧
        Φ (envCons y ρ ∘ slotMap),
      (PureDelta0.bex 0 ((valD_pure 1 2 (Encodable.encode c) 3 0).and
        (hΦ.reindex slotMap))).of_iff fun _ => Iff.rfl, fun ρ h0 h1 n h2 => ?_⟩
    have key : ∀ k : ℕ, Φ (envCons (zfNat k) ρ ∘ slotMap) ↔ R (fun i => rd ℕ (ρ (i + 3))) k := by
      intro k
      have e : (fun i => rd ℕ ((envCons (zfNat k) ρ ∘ slotMap) (i + 3))) =
          fun i => rd ℕ (ρ (i + 3)) := by
        funext i
        first | rfl | simp [slotMap]
      have hk := hsem (envCons (zfNat k) ρ ∘ slotMap) h0 h1 k rfl
      rwa [e] at hk
    show (∃ y ∈ ρ 0, ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) y ∧
        Φ (envCons y ρ ∘ slotMap)) ↔ R (fun i => rd ℕ (ρ (i + 3))) (f n)
    rw [h0, h1, h2]
    exact (exists_valD_iff hc n (fun y => Φ (envCons y ρ ∘ slotMap))).trans (key (f n))
  | congr _ e ih =>
    obtain ⟨Φ, hΦ, hsem⟩ := ih
    exact ⟨Φ, hΦ, fun ρ h0 h1 n h2 => (hsem ρ h0 h1 n h2).trans (e _ _)⟩

/-- **The ground parameter is in every transitive model.** -/
theorem arithParam_mem {N : Set ZFSet.{u}} [TransitiveModel N] : arithParam.{u} ∈ N := by
  have hT : DefinablePred N (fun ρ => UnivRel (de ℕ (ρ 0)) (de ℕ (ρ 1)) (de ℕ (ρ 2))) :=
    (arith_definable_gen univRel_arith (fun i => i) (Term.natPair (Term.ofDef (.var 0))
      (Term.natPair (Term.ofDef (.var 1)) (Term.ofDef (.var 2))))).of_iff fun ρ _ => by
        simp only [Nat.unpair_pair]
  have hP : DefinablePred N (fun ρ => ρ 2 = ZFSet.pair (ρ 1) (ρ 0)) :=
    (Delta0Pred.isPair TransitiveModel.trans TransitiveModel.nonempty 1 0 2).toDefinable
  have h : DefinablePred N (fun ρ => ∃ c ∈ (ZFSet.omega : ZFSet.{u}),
      ∃ x ∈ (ZFSet.omega : ZFSet.{u}), ρ 0 = ZFSet.pair c x ∧
        UnivRel (de ℕ c) (de ℕ x) (de ℕ (ρ 1))) :=
    (DefinablePred.bex_const TransitiveModel.trans TransitiveModel.omega_mem
      (DefinablePred.bex_const TransitiveModel.trans TransitiveModel.omega_mem
        (hP.and (hT.reindex fun | 0 => 1 | 1 => 0 | _ => 3)))).of_iff fun _ _ => Iff.rfl
  unfold arithParam
  refine TransitiveModel.pairSep_mem ?_ ?_ ?_
  · exact h
  · exact TransitiveModel.prod_mem TransitiveModel.omega_mem TransitiveModel.omega_mem
  · exact TransitiveModel.omega_mem

/-- The form of `arith_pure` for relations on a `Primcodable` type: the code of the element at
`ρ 2`. -/
theorem arithOn_pure {α : Type*} [Primcodable α] {R : E1154.CTM.Oracle → α → Prop}
    (h : E1154.CTM.ArithOn R) :
    ∃ Φ : (ℕ → ZFSet.{u}) → Prop, PureDelta0 Φ ∧ ∀ ρ : ℕ → ZFSet.{u},
      ρ 0 = ZFSet.omega → ρ 1 = arithParam.{u} → ∀ a : α, ρ 2 = zfNat (Encodable.encode a) →
        (Φ ρ ↔ R (fun i => rd ℕ (ρ (i + 3))) a) := by
  obtain ⟨Φ, hΦ, hsem⟩ := arith_pure h
  refine ⟨Φ, hΦ, fun ρ h0 h1 a h2 => (hsem ρ h0 h1 _ h2).trans ?_⟩
  constructor
  · rintro ⟨a', ha', hR⟩
    rw [Encodable.encodek] at ha'
    cases ha'
    exact hR
  · intro hR
    exact ⟨a, Encodable.encodek a, hR⟩

/-- The form of `arith_pure` in which the number is any member of `ω` at `ρ 2`. -/
theorem arith_pure_mem {R : E1154.CTM.Oracle → ℕ → Prop} (h : E1154.CTM.Arith R) :
    ∃ Φ : (ℕ → ZFSet.{u}) → Prop, PureDelta0 Φ ∧ ∀ ρ : ℕ → ZFSet.{u},
      ρ 0 = ZFSet.omega → ρ 1 = arithParam.{u} →
        (Φ ρ ↔ ∃ n : ℕ, ρ 2 = zfNat n ∧ R (fun i => rd ℕ (ρ (i + 3))) n) := by
  obtain ⟨Φ, hΦ, hsem⟩ := arith_pure h
  refine ⟨fun ρ => ρ 2 ∈ ρ 0 ∧ Φ ρ, (PureDelta0.mem 2 0).and hΦ, fun ρ h0 h1 => ?_⟩
  constructor
  · rintro ⟨h2, hΦρ⟩
    rw [h0] at h2
    obtain ⟨n, hn⟩ := mem_omega_iff.mp h2
    exact ⟨n, hn, (hsem ρ h0 h1 n hn).mp hΦρ⟩
  · rintro ⟨n, hn, hR⟩
    refine ⟨?_, (hsem ρ h0 h1 n hn).mpr hR⟩
    rw [h0, hn]
    exact zfNat_mem_omega n

/-- Graphs of primitive recursive functions, uniformly bounded with the parameter. -/
theorem primrec_pure {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ Φ : (ℕ → ZFSet.{u}) → Prop, PureDelta0 Φ ∧ ∀ ρ : ℕ → ZFSet.{u},
      ρ 0 = ZFSet.omega → ρ 1 = arithParam.{u} → ∀ n m : ℕ, ρ 2 = zfNat n → ρ 3 = zfNat m →
        (Φ ρ ↔ f n = m) := by
  obtain ⟨c, hc⟩ := exists_code_primrec hf
  refine ⟨fun ρ => ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) (ρ 3),
    valD_pure 0 1 (Encodable.encode c) 2 3, fun ρ h0 h1 n m h2 h3 => ?_⟩
  show ValD (ρ 0) (ρ 1) (Encodable.encode c) (ρ 2) (ρ 3) ↔ f n = m
  rw [h0, h1, h2, h3]
  exact (valD_iff hc n m).trans eq_comm

end ForcingToolkit.CTM
