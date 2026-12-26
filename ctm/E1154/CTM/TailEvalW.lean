import E1154.CTM.TailCodeW
import E1154.CTM.TailEvalWCore
import E1154.CTM.TailCodeMapW

/-!
# The canonical evaluation of ground tables: the raw data (WP3b, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 step 4): for a condition `q` in table form
(`ValidW`, `TailValid.lean`), the raw data of its ground tables (`rawW`, `TailCodeW.lean`)
satisfy the conditions of `TailRawD.Ok`.

* `rawW_ok`: the raw data of a condition in table form satisfy `TailRawD.Ok` (ordinals, the
  least coordinate `θ`, injective activation heights, finite tree tables), given finite bits
  tables;
* `rawW_ok_of_codeMapW`: the same for the numbering of a code map (`TailCodeMapW.lean`);
* `wAent_finite`, `wBent_finite`: the tree tables give finitely many entries per coordinate and
  height, the bits tables finitely many bit entries per digit.

The evaluation itself is in `TailEvalWTree.lean` (the trees, CE1) and `TailEvalWBits.lean` (the
bits); the combinatorial part is `TailEvalWCore.lean`.

Search record (26 Dec 2026): `TailValid` (`ValidW`, `TreeTab`, `BitsTab`), WP2's `TailRound`
(`ReadsBy`, `IsTable`), `TailCodeW` (`rawW`), `TailEvalWCore`, `TailCodeMapW`,
topology-by-example (`mem_csIterP`, `csIter_isOrdinal`, `csIter_subset_kappa`, `nt_zfNat`). New:
everything below.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

/-! ### Small facts -/

/-- The number of the code of a node. -/
theorem nt_en (s : List ℕ) : nt (en s : ZFSet.{u}) = Encodable.encode s := nt_zfNat _

theorem wLv_eq {LT : ZFSet.{u}} {pre : ℕ → ZFSet.{u}} {e : ZFSet.{u} → ℕ} {ξ : ZFSet.{u}}
    (h : pre (e ξ) = ξ) : wLv LT pre (e ξ) = nt (apply LT ξ) := by
  unfold wLv
  rw [h]

/-- The code of a coordinate of `q` is a tail code iff the coordinate is at least `θ`. -/
theorem mem_wR_iff {θ q : ZFSet.{u}} {e : ZFSet.{u} → ℕ} (he : Set.InjOn e (dom q))
    {η : ZFSet.{u}} (hη : η ∈ dom q) : e η ∈ wR θ q e ↔ θ ⊆ η := by
  constructor
  · rintro ⟨η', ⟨hη'q, hθη'⟩, heq⟩
    rwa [he hη hη'q heq]
  · intro h
    exact ⟨η, ⟨hη, h⟩, rfl⟩

theorem reqSet_finite (e : ZFSet.{u} → ℕ) {F : ZFSet.{u}} (hF : F.toSet.Finite) (f : ZFSet.{u}) :
    (reqSet e F f).Finite :=
  finite_pairSet (PF := fun η => η ∈ F) hF e (fun η => nt (apply f η))

variable (M : CTM.{u}) {β : ZFSet.{u}} (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

theorem isOrdinal_of_mem_dom {q η : ZFSet.{u}} (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hη : η ∈ dom q) : η.IsOrdinal :=
  (csIter_isOrdinal (iterSpec M) hβ).mem (((mem_csIterP (iterSpec M) hβ).mp hq).2.2.1 hη)

theorem mem_aleph2In_of_mem_dom {q η : ZFSet.{u}} (hq : q ∈ (csIterPoset M (iterSpec M) hβ).P)
    (hη : η ∈ dom q) : η ∈ aleph2In M.carrier :=
  csIter_subset_kappa (iterSpec M) hβ (((mem_csIterP (iterSpec M) hβ).mp hq).2.2.1 hη)

/-! ### Finiteness and the conditions on the raw data -/

/-- The tree tables of a condition in table form have finitely many entries. -/
theorem wAent_finite {θ q TT : ZFSet.{u}} {e : ZFSet.{u} → ℕ} (he : Set.InjOn e (dom q))
    (hTT : ∀ ξ, IsTailOf θ q ξ → ∀ h ∈ ZFSet.omega.{u}, ZFSet.pair ξ h ∈ dom TT ∧
      ∃ F tab, apply TT (ZFSet.pair ξ h) = ZFSet.pair F tab ∧ TreeTab M q ξ h F tab)
    (c h : ℕ) : {n | Nat.pair (Nat.pair c h) n ∈ wAent θ q TT e}.Finite := by
  by_cases hc : ∃ ξ, IsTailOf θ q ξ ∧ c = e ξ
  · obtain ⟨ξ, hξ, rfl⟩ := hc
    obtain ⟨-, F, tab, hFt, -, -, _, -, hRB⟩ := hTT ξ hξ (zfNat h) (zfNat_mem_omega h)
    obtain ⟨⟨-, -, hfin, -⟩, -⟩ := hRB
    refine (finite_codes hfin (reqSet e F)).subset ?_
    rintro n ⟨ξ', hξ', h', F', tab', hFt', f, hf, n', hn', hm⟩
    obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp hm
    obtain ⟨h2, rfl⟩ := Nat.pair_eq_pair.mp h1
    obtain rfl : ξ = ξ' := he hξ.1 hξ'.1 h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hFt.symm.trans hFt')
    exact ⟨f, hf, hn'⟩
  · refine Set.finite_empty.subset ?_
    rintro n ⟨ξ', hξ', h', F', tab', hFt', f, hf, n', hn', hm⟩
    exact absurd ⟨ξ', hξ', (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hm).1).1⟩ hc

/-- **The bits tables give finitely many bit entries per digit.** -/
theorem wBent_finite {τ q₀ BT : ZFSet.{u}} (e : ZFSet.{u} → ℕ)
    (hbt : ∀ j ∈ ZFSet.omega.{u}, j ∈ dom BT ∧
      ∃ F tab, apply BT j = ZFSet.pair F tab ∧ BitsTab M hβ τ q₀ j F tab) (j : ℕ) :
    {n | Nat.pair j n ∈ wBent BT e}.Finite := by
  obtain ⟨-, F, tab, hFt, -, -, hRB⟩ := hbt (zfNat j) (zfNat_mem_omega j)
  obtain ⟨⟨-, -, hfin, -⟩, -⟩ := hRB
  refine (finite_codes hfin (reqSet e F)).subset ?_
  rintro n ⟨j', F', tab', hFt', f, hf, n', hn', hm⟩
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hm
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hFt.symm.trans hFt')
  exact ⟨f, hf, hn'⟩

/-- **The raw data of a condition in table form are a frozen tail system**, given finite bits
tables. -/
theorem rawW_ok {τ θ q TT BT LT : ZFSet.{u}} (hv : ValidW M hβ τ θ q TT BT LT)
    {e : ZFSet.{u} → ℕ} {pre : ℕ → ZFSet.{u}} (he : Set.InjOn e (dom q))
    (hpre : ∀ ξ ∈ dom q, pre (e ξ) = ξ) {Bfz Bent Bbit : Set ℕ}
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) :
    (rawW θ q TT LT e pre Bfz Bent Bbit).Ok := by
  obtain ⟨hqP, hθ, -, -, -, -, -, -, hTT, -, hLT, hLTi⟩ := hv
  have hord : ∀ η ∈ dom q, η.IsOrdinal := fun η hη => isOrdinal_of_mem_dom M hβ hqP hη
  refine ⟨⟨θ, ⟨hθ, fun _ h => h⟩, rfl⟩, ?_, ?_, ?_, ?_, wAent_finite M he hTT, hB⟩
  · rintro c ⟨ξ, hξ, rfl⟩
    show (pre (e ξ)).IsOrdinal
    rw [hpre ξ hξ.1]
    exact hord ξ hξ.1
  · rintro c₁ ⟨ξ₁, h₁, rfl⟩ c₂ ⟨ξ₂, h₂, rfl⟩ h
    have h' : pre (e ξ₁) = pre (e ξ₂) := h
    rw [hpre ξ₁ h₁.1, hpre ξ₂ h₂.1] at h'
    rw [h']
  · rintro c ⟨ξ, hξ, rfl⟩
    show pre (e θ) = pre (e ξ) ∨ pre (e θ) ∈ pre (e ξ)
    rw [hpre θ hθ, hpre ξ hξ.1]
    exact eq_or_mem_of_subset (hord θ hθ) (hord ξ hξ.1) hξ.2
  · rintro c₁ ⟨ξ₁, h₁, rfl⟩ c₂ ⟨ξ₂, h₂, rfl⟩ h
    have h' : wLv LT pre (e ξ₁) = wLv LT pre (e ξ₂) := h
    rw [wLv_eq (hpre ξ₁ h₁.1), wLv_eq (hpre ξ₂ h₂.1)] at h'
    have hω₁ := (hLT ξ₁ h₁).2.1
    have hω₂ := (hLT ξ₂ h₂).2.1
    have hap : apply LT ξ₁ = apply LT ξ₂ :=
      (zfNat_nt hω₁).symm.trans ((congrArg zfNat h').trans (zfNat_nt hω₂))
    rw [hLTi ξ₁ ξ₂ h₁ h₂ hap]

/-- `rawW_ok` for the numbering of a code map. -/
theorem rawW_ok_of_codeMapW {τ θ q TT BT LT ecode pset : ZFSet.{u}}
    (hv : ValidW M hβ τ θ q TT BT LT) (hc : CodeMapW M q ecode pset) {Bfz Bent Bbit : Set ℕ}
    (hB : ∀ j, {n | Nat.pair j n ∈ Bent}.Finite) :
    (rawW θ q TT LT (eOf ecode) (preOf pset) Bfz Bent Bbit).Ok :=
  rawW_ok M hβ hv hc.inj hc.inv hB

end E1154.CTM.Iterand
