import Mathlib
import E1154.CTM.CodedStep
import E1154.Assembly

/-!
# Eventual values of the run on codes (WP5)

The stabilized tables `Tstar` and the final lists `Lfin` are eventual values of the run
(`Tstar_offer_eq_iff`, `Lfin_eq_iff`). On codes: the packed code of the final state
`sfin = ⟨Tstar, Lfin⟩` is the eventual section of the code of the run (`evS_runCode`), a set
arithmetical in the code of the run (`arith_evS`). From the final state, the exception code of
all groups is arithmetical (`excCodeC_iff`, `arith_excCodeC`), through the substitution `σS` of
the coded step: the oracles 7 and 8 at group `ℓ` are the cuts of the entries of `Lfin ℓ`.

Search record (25 Dec 2026): core `Final` (`stop`, `Tstar_eq`, `lst_final`), `Assembly`
(`excCode`), WP5 `CodedStep` (`stCode`, `σS`, `sec_σS_seven`, `len_mem`), `CodedExc`
(`MarkC`, `markC_iff`, `arith_markC`, the pattern of `excC_iff`), `ArithSubst` (`substP`). Mathlib
has no eventual-value operator on sets of numbers. The rest is new.
-/

open Encodable

namespace E1154.CTM

open Erdos1154 E1154

/-! ## Eventual sections -/

/-- The eventual section of a tagged set: `m` is in column `u` for all large `u`. -/
def evS (R : Set ℕ) : Set ℕ := {m | ∃ u₀, ∀ u, u₀ ≤ u → Nat.pair u m ∈ R}

theorem evS_tagS {S : ℕ → Set ℕ} {S' : Set ℕ}
    (h : ∀ m, ∃ u₀, ∀ u, u₀ ≤ u → (m ∈ S u ↔ m ∈ S')) : evS (tagS S) = S' := by
  ext m
  obtain ⟨u₁, hu₁⟩ := h m
  simp only [evS, Set.mem_setOf_eq, pair_mem_tagS]
  constructor
  · rintro ⟨u₀, hu₀⟩
    exact (hu₁ _ (le_max_left u₁ u₀)).mp (hu₀ _ (le_max_right _ _))
  · intro hm
    exact ⟨u₁, fun u hu => (hu₁ u hu).mpr hm⟩

theorem arith_evS (i : ℕ) : ArithOn fun O (m : ℕ) => m ∈ evS (O i) := by
  have h : ArithOn fun O (q : (ℕ × ℕ) × ℕ) => q.1.2 ≤ q.2 → Nat.pair q.2 q.1.1 ∈ O i :=
    ArithOn.imp (ArithOn.le (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (ArithOn.mem i (Primrec₂.natPair.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
  have h' : ArithOn fun O (p : ℕ × ℕ) => ∀ u, p.2 ≤ u → Nat.pair u p.1 ∈ O i :=
    ArithOn.all (P := fun O (p : ℕ × ℕ) (u : ℕ) => p.2 ≤ u → Nat.pair u p.1 ∈ O i) h
  exact (ArithOn.ex (P := fun O (m u₀ : ℕ) => ∀ u, u₀ ≤ u → Nat.pair u m ∈ O i) h').of_iff
    fun _ _ => Iff.rfl

/-! ## The final state -/

section Codes

variable {I : Type} [LinearOrder I] (ι : I ↪ ℕ)

theorem mem_rowCode_pair (T : Tables I) (μ : Move I) (a : Asg) (F : ℕ) :
    Nat.pair (encode (mcode ι μ, a)) F ∈ rowCode ι T ↔
      ∀ x, Cons ι a x → gcode (T.offer μ x) = F := by
  constructor
  · rintro ⟨μ', a', F', h, hall⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp h
    obtain ⟨h3, rfl⟩ := Prod.mk.inj (Encodable.encode_injective h1)
    obtain rfl := mcode_injective ι h3
    exact hall
  · intro h
    exact ⟨μ, a, F, rfl, h⟩

theorem lcut_congr {L L' : ℕ → List ((ℝ × ℝ) × ℕ)} (k n : ℕ)
    (h : L (Nat.unpair (Nat.unpair n).1).1 = L' (Nat.unpair (Nat.unpair n).1).1) :
    n ∈ lcut L k ↔ n ∈ lcut L' k := by
  simp only [lcut, entry, Set.mem_setOf_eq, h]

theorem llen_congr {L L' : ℕ → List ((ℝ × ℝ) × ℕ)} (n : ℕ)
    (h : L (Nat.unpair n).1 = L' (Nat.unpair n).1) : n ∈ llen L ↔ n ∈ llen L' := by
  simp only [llen, Set.mem_setOf_eq, h]

theorem stPart_one (s : Setup.St I) : stPart ι s 1 = lcut s.lst 0 := by simp [stPart]
theorem stPart_two (s : Setup.St I) : stPart ι s 2 = lcut s.lst 1 := by simp [stPart]
theorem stPart_three (s : Setup.St I) : stPart ι s 3 = llen s.lst := by simp [stPart]
theorem stPart_zero (s : Setup.St I) : stPart ι s 0 = rowCode ι s.tab := by simp [stPart]
theorem stPart_of (s : Setup.St I) {k : ℕ} (hk : 4 ≤ k) : stPart ι s k = ∅ := by
  simp [stPart, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
    show k ≠ 3 by omega]

end Codes

section Final

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ) (P : Setup I) (ℓ0 : ℕ)

theorem lst_lt (u ℓ : ℕ) (hℓ : ℓ < ℓ0) : P.lst ℓ0 u ℓ = [] := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [P.lst_succ]
    split
    · have hv : ℓ < Setup.vis ℓ0 u := by unfold Setup.vis; omega
      unfold Setup.newLst
      rw [if_neg (by omega), if_neg (by omega)]
      exact ih
    · exact ih

variable (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ)

/-- The final state: the stabilized tables and the final lists. -/
noncomputable def sfin : Setup.St I := ⟨P.Tstar ℓ0 hG, P.Lfin ℓ0 hG⟩

theorem lst_eventually (ℓ : ℕ) : ∃ u₀, ∀ u, u₀ ≤ u → P.lst ℓ0 u ℓ = P.Lfin ℓ0 hG ℓ := by
  by_cases hℓ : ℓ0 ≤ ℓ
  · exact ⟨_, fun u hu => P.lst_final ℓ0 hG ℓ u hℓ hu⟩
  · refine ⟨0, fun u _ => ?_⟩
    rw [lst_lt P ℓ0 u ℓ (by omega)]
    unfold Setup.Lfin
    rw [lst_lt P ℓ0 _ ℓ (by omega)]

theorem rowCode_eventually (n : ℕ) : ∃ u₀, ∀ u, u₀ ≤ u →
    (n ∈ rowCode ι (P.tab ℓ0 u) ↔ n ∈ rowCode ι (P.Tstar ℓ0 hG)) := by
  by_cases hn : ∃ (μ : Move I) (a : Asg) (F : ℕ), n = Nat.pair (encode (mcode ι μ, a)) F
  · obtain ⟨μ, a, F, rfl⟩ := hn
    refine ⟨P.stop ℓ0 hG (μ.2 - ℓ0), fun u hu => ?_⟩
    rw [mem_rowCode_pair, mem_rowCode_pair, P.Tstar_eq ℓ0 hG μ u hu]
  · refine ⟨0, fun u _ => ⟨?_, ?_⟩⟩
    · rintro ⟨μ, a, F, h, -⟩
      exact absurd ⟨μ, a, F, h⟩ hn
    · rintro ⟨μ, a, F, h, -⟩
      exact absurd ⟨μ, a, F, h⟩ hn

theorem stPart_eventually (k n : ℕ) : ∃ u₀, ∀ u, u₀ ≤ u →
    (n ∈ stPart ι (P.run ℓ0 u) k ↔ n ∈ stPart ι (sfin P ℓ0 hG) k) := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · obtain ⟨u₀, hu⟩ := rowCode_eventually ι P ℓ0 hG n
      refine ⟨u₀, fun u h => ?_⟩
      rw [stPart_zero, stPart_zero]
      exact hu u h
    · obtain ⟨u₀, hu⟩ := lst_eventually P ℓ0 hG (Nat.unpair (Nat.unpair n).1).1
      refine ⟨u₀, fun u h => ?_⟩
      rw [stPart_one, stPart_one]
      exact lcut_congr 0 n (hu u h)
    · obtain ⟨u₀, hu⟩ := lst_eventually P ℓ0 hG (Nat.unpair (Nat.unpair n).1).1
      refine ⟨u₀, fun u h => ?_⟩
      rw [stPart_two, stPart_two]
      exact lcut_congr 1 n (hu u h)
    · obtain ⟨u₀, hu⟩ := lst_eventually P ℓ0 hG (Nat.unpair n).1
      refine ⟨u₀, fun u h => ?_⟩
      rw [stPart_three, stPart_three]
      exact llen_congr n (hu u h)
  · exact ⟨0, fun u _ => by rw [stPart_of ι _ hk, stPart_of ι _ hk]⟩

/-- **The final state is the eventual value of the run, on codes.** -/
theorem evS_runCode :
    evS (tagS fun u => stCode ι (P.run ℓ0 u)) = stCode ι (sfin P ℓ0 hG) :=
  evS_tagS fun m => stPart_eventually ι P ℓ0 hG (Nat.unpair m).1 (Nat.unpair m).2

/-- The row code of the stabilized tables, read from the final state. -/
theorem rowCode_Tstar :
    rowCode ι (P.Tstar ℓ0 hG) = {n | Nat.pair 0 n ∈ stCode ι (sfin P ℓ0 hG)} := by
  ext n
  simp only [Set.mem_setOf_eq, stCode, pair_mem_tagS, stPart_zero]
  rfl

end Final

/-! ## The exception code on codes -/

/-- Membership of the coded point `(n, (a, b), (c, e))`, i.e. of the square `(a - b, c - e)` at
level `n`, in the exception code, read from the final state in `B 0` and the line graph in
`B 4`. -/
def ExcCodeC (E : ExcData) (ℓ0 : ℕ) (B : Oracle) (p : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  ∃ ℓ, (ℓ ≤ p.1 ∧ ℓ0 ≤ ℓ) ∧ ∃ m, Nat.pair 3 (Nat.pair ℓ m) ∈ B 0 ∧
    ∃ j, (grpC E.toHitData ℓ j ∧ E.bs j = p.1) ∧ ∃ t, (∀ i, i ∈ fdec t → i < m) ∧
      (fdec t).card < E.K ∧ MarkC E (σS B ℓ) j t (p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2)

section ExcCode

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ) (P : Setup I) (ℓ0 : ℕ)
  (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ)

/-- **The exception code on codes.** -/
theorem excCodeC_iff {E : ExcData} (hE : E.Agrees P) {B : Oracle}
    (hB : B 0 = stCode ι (sfin P ℓ0 hG))
    (hB4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ B 4 ↔ ((ia : ℤ) - ib) ∈ P.c n)
    (p : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :
    ExcCodeC E ℓ0 B p ↔
      ((p.2.1.1 : ℤ) - p.2.1.2, (p.2.2.1 : ℤ) - p.2.2.2) ∈ P.excCode ℓ0 hG p.1 := by
  classical
  unfold ExcCodeC Setup.excCode
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]
  refine exists_congr fun ℓ => and_congr_right fun _ => ?_
  have hL : ∀ i < ((P.Lfin ℓ0 hG ℓ).map Prod.fst).length,
      IsCutCode (sec (σS B ℓ) 7 i) (((P.Lfin ℓ0 hG ℓ).map Prod.fst).getD i 0).1 ∧
      IsCutCode (sec (σS B ℓ) 8 i) (((P.Lfin ℓ0 hG ℓ).map Prod.fst).getD i 0).2 := by
    intro i hi
    rw [sec_σS_seven ι hB, sec_σS_eight ι hB]
    have e : ((P.Lfin ℓ0 hG ℓ).map Prod.fst).getD i 0 = entry (sfin P ℓ0 hG).lst ℓ i := by
      show _ = ((P.Lfin ℓ0 hG ℓ).getD i ((0, 0), 0)).1
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
        List.getElem_map]
    rw [e]
    exact ⟨isCutCode_cutSet _, isCutCode_cutSet _⟩
  have h4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ σS B ℓ 4 ↔ ((ia : ℤ) - ib) ∈ P.c n := by
    intro n ia ib
    rw [σS_of ℓ 4 (by norm_num) (by norm_num) (by norm_num)]
    exact hB4 n ia ib
  constructor
  · rintro ⟨m, hm, j, ⟨hj, hbs⟩, t, ht, hK, hM⟩
    rw [len_mem ι hB] at hm
    subst hm
    have ht' : ∀ i, i ∈ fdec t → i < ((P.Lfin ℓ0 hG ℓ).map Prod.fst).length := fun i hi => by
      rw [List.length_map]
      exact ht i hi
    refine ⟨j, ⟨(grpC_iff hE.hit ℓ j).mp hj, by rw [← hE.hit.bs]; exact hbs⟩, fdec t, ?_,
      (markC_iff P hE h4 _ hL j t ht' _).mp hM⟩
    simp only [Setup.subs, Finset.mem_filter, Finset.mem_powerset, hE.K] at hK ⊢
    exact ⟨fun i hi => Finset.mem_range.mpr (ht i hi), hK⟩
  · rintro ⟨j, ⟨hj, hbs⟩, T, hT, hQ⟩
    simp only [Setup.subs, Finset.mem_filter, Finset.mem_powerset] at hT
    have ht : ∀ i, i ∈ fdec (fcode T) → i < ((P.Lfin ℓ0 hG ℓ).map Prod.fst).length :=
      fun i hi => by
        rw [fdec_fcode] at hi
        rw [List.length_map]
        exact Finset.mem_range.mp (hT.1 hi)
    refine ⟨((sfin P ℓ0 hG).lst ℓ).length, (len_mem ι hB ℓ _).mpr rfl, j,
      ⟨(grpC_iff hE.hit ℓ j).mpr hj, by rw [hE.hit.bs]; exact hbs⟩, fcode T,
      fun i hi => by have h' := ht i hi; rw [List.length_map] at h'; exact h', by rw [fdec_fcode, hE.K]; exact hT.2, ?_⟩
    rw [markC_iff P hE h4 _ hL j _ ht, fdec_fcode]
    exact hQ

end ExcCode

section ArithFinal

variable {E : ExcData} (hE : E.Prim)

include hE in
theorem arith_excCodeC (ℓ0 : ℕ) :
    ArithOn fun B (p : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) => ExcCodeC E ℓ0 B p := by
  have hbs := hE.hit.bs
  have hm := (arith_markC hE).substP σS arith_σS
  have hg : ArithOn fun _ (x : ℕ × ℕ) => grpC E.toHitData x.1 x.2 := by
    have hs0 := hE.hit
    unfold grpC
    arith [hbs, primrec_Nk']
  -- projections at depth four: `(((p, ℓ), m), j), t`
  have pp : Primrec fun x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have pl : Primrec fun x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have pm : Primrec fun x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec fun x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have pt : Primrec fun x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => x.2 :=
    Primrec.snd
  have pq : Primrec fun x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      (x.1.1.1.1.2.1.1, x.1.1.1.1.2.1.2, x.1.1.1.1.2.2.1, x.1.1.1.1.2.2.2) :=
    Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp pp)))
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp pp)))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pp)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pp)))))
  have hmark : ArithOn fun B (x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) =>
      MarkC E (σS B x.1.1.1.2) x.1.2 x.2
        (x.1.1.1.1.2.1.1, x.1.1.1.1.2.1.2, x.1.1.1.1.2.2.1, x.1.1.1.1.2.2.2) :=
    hm.comp (f := fun x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      (x.1.1.1.2, (x.1.2, (x.2,
        (x.1.1.1.1.2.1.1, x.1.1.1.1.2.1.2, x.1.1.1.1.2.2.1, x.1.1.1.1.2.2.2)))))
      (Primrec.pair pl (Primrec.pair pj (Primrec.pair pt pq)))
  have hall : ArithOn fun _ (x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) =>
      ∀ i, i ∈ fdec x.2 → i < x.1.1.2 :=
    ArithOn.all (P := fun _ (x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) (i : ℕ) =>
      i ∈ fdec x.2 → i < x.1.1.2)
      (ArithOn.imp (ArithOn.fmem Primrec.snd (pt.comp Primrec.fst))
        (ArithOn.lt Primrec.snd (pm.comp Primrec.fst)))
  have hcard : ArithOn fun _ (x : ((((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) =>
      (fdec x.2).card < E.K :=
    ArithOn.lt (primrec_card' pt) (Primrec.const _)
  unfold ExcCodeC
  refine ArithOn.ex (ArithOn.and (ArithOn.and (ArithOn.le Primrec.snd
    (Primrec.fst.comp Primrec.fst)) (ArithOn.le (Primrec.const ℓ0) Primrec.snd))
    (ArithOn.ex (ArithOn.and (ArithOn.mem 0 (Primrec₂.natPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
    (ArithOn.ex (ArithOn.and (ArithOn.and
      (hg.comp (f := fun x : (((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => (x.1.1.2, x.2))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (ArithOn.eq (hbs.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
    (ArithOn.ex (ArithOn.and hall (ArithOn.and hcard hmark))))))))


/-- The decoding of a number as a coded point `(n, (a, b), (c, e))`. -/
def ptDec (m : ℕ) : ℕ × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((Nat.unpair m).1, ((Nat.unpair (Nat.unpair (Nat.unpair m).2).1).1,
    (Nat.unpair (Nat.unpair (Nat.unpair m).2).1).2), ((Nat.unpair (Nat.unpair (Nat.unpair m).2).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair m).2).2).2))

theorem primrec_ptDec : Primrec ptDec := by
  have hu : Primrec Nat.unpair := Primrec.unpair
  have h2 : Primrec fun m : ℕ => Nat.unpair (Nat.unpair m).2 := hu.comp (Primrec.snd.comp hu)
  have hA : Primrec fun m : ℕ => Nat.unpair (Nat.unpair (Nat.unpair m).2).1 :=
    hu.comp (Primrec.fst.comp h2)
  have hB : Primrec fun m : ℕ => Nat.unpair (Nat.unpair (Nat.unpair m).2).2 :=
    hu.comp (Primrec.snd.comp h2)
  exact Primrec.pair (Primrec.fst.comp hu) (Primrec.pair (Primrec.pair (Primrec.fst.comp hA)
    (Primrec.snd.comp hA)) (Primrec.pair (Primrec.fst.comp hB) (Primrec.snd.comp hB)))

/-- A relation on coded points, read on numbers of the form `⟪n, ⟪⟪a, b⟫, ⟪c, e⟫⟫⟫`. -/
theorem ArithOn.toArith_pt {R : Oracle → ℕ × (ℕ × ℕ) × (ℕ × ℕ) → Prop} (h : ArithOn R) :
    Arith fun O m => ∃ n a b c e : ℕ, m = Nat.pair n (Nat.pair (Nat.pair a b) (Nat.pair c e)) ∧
      R O (n, (a, b), (c, e)) := by
  refine ((h.comp primrec_ptDec).toArith).congr fun O m => ?_
  constructor
  · intro hm
    refine ⟨_, _, _, _, _, ?_, hm⟩
    simp only [Nat.pair_unpair]
  · rintro ⟨n, a, b, c, e, rfl, hr⟩
    simpa only [ptDec, Nat.unpair_pair] using hr

end ArithFinal

end E1154.CTM
