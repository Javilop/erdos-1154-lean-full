/-
Parts of this file are adapted from DRMacIver/topology-by-example@bc1c08a (Apache 2.0,
Copyright (c) 2026 David R. MacIver): `definable2_forces_cons` is the private
`definable_forces_cons` of `Forcing/QSetIteration/Truth.lean`, and `exists_sepName` generalizes
`exists_powN` of `Forcing/TreePoset/Stage.lean` from one parameter name to a sequence of them.
Modified 2026 for Javilop/erdos-1154-lean-full (WP2).
-/
import TopologyByExample.Forcing.Iteration.CountableSupport

/-!
# Separation names

For a bounded formula `R` and names `ν i` in a countable transitive model, the elements `x` of a
ground set of names `C` whose values satisfy `R (x, val G ν)` are the value of one name, for every
generic `G` at once (`exists_sepName`). With `C` the check names of `ω` this is the name of
`{x ∈ ω | R (x, val G ν)}` (`exists_sepName_omega`).

Search record (26 Dec 2026, rule 1): topology-by-example has `exists_powN`
(`Forcing/TreePoset/Stage.lean`), whose formula sees only one parameter name, and the private
`definable_forces_cons` (`Forcing/QSetIteration/Truth.lean`); Mathlib has no forcing. Both are
adapted here (a private declaration cannot be imported).
-/

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TransitiveModel

variable (M : CTM.{u}) (P : ForcingPoset M.carrier)

/-- The forcing relation of a fixed formula, with the first two variables free and the others
fixed names of the model, is definable (topology-by-example's private `definable_forces_cons`). -/
theorem definable2_forces_cons (φ : ZFFormula) {ν : ℕ → ZFSet.{u}}
    (hν : ∀ i, ν i ∈ M.carrier) :
    Definable2 M.carrier (fun p c ↦ Forces P φ p (envCons c ν)) := by
  obtain ⟨ψ, σ, hσ, hψ⟩ := definable_forces P φ
  let f (n : ℕ) : ℕ := if n % 2 = 1 then 2 * (2 * (n / 2) + 1) + 1 else
    if n = 0 then 0 else if n = 2 then 2 else 2 * (2 * (n / 2 - 2)) + 1
  refine ⟨ψ.reindex f, interleave ν σ, interleave_mem hν hσ, fun η hη ↦ ?_⟩
  rw [realize_reindex]
  have he : interleave η (interleave ν σ) ∘ f =
      interleave (envCons (η 0) (envCons (η 1) ν)) σ := by
    funext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | _ | k
      · exact interleave_even η _ 0
      · have h : f (2 * (0 + 1)) = 2 * 1 := by simp [f]
        rw [Function.comp_apply, h, interleave_even]
        exact (interleave_even _ σ 1).symm
      · have h : f (2 * (k + 1 + 1)) = 2 * (2 * k) + 1 := by
          simp only [f]; split_ifs <;> omega
        rw [Function.comp_apply, h, interleave_odd, interleave_even, interleave_even]
        rfl
    · have h : f (2 * k + 1) = 2 * (2 * k + 1) + 1 := by
        simp only [f]; split_ifs <;> omega
      rw [Function.comp_apply, h, interleave_odd, interleave_odd, interleave_odd]
  rw [he, ← hψ _ fun i ↦ by
    rcases i with _ | _ | i
    exacts [hη 0, hη 1, hν i]]
  exact Iff.rfl

theorem pair_mem_pairSep {R : ZFSet.{u} → ZFSet.{u} → Prop} {A B a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ ZFSet.pairSep R A B ↔ a ∈ A ∧ b ∈ B ∧ R a b := by
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a', ha, b', hb, he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨a, ha, b, hb, rfl, h⟩

/-- **Separation names.** The elements of a ground set `C` of names whose values satisfy a
bounded formula, with fixed parameter names `ν`, are named uniformly in the generic filter. -/
theorem exists_sepName {R : (ℕ → ZFSet.{u}) → Prop} (hR : PureDelta0 R) {C : ZFSet.{u}}
    (hC : C ∈ M.carrier) (hCn : ∀ τ ∈ C, IsName P.P τ) {ν : ℕ → ZFSet.{u}}
    (hν : ∀ i, ν i ∈ M.carrier) (hνn : ∀ i, IsName P.P (ν i)) :
    ∃ τ ∈ M.carrier, IsName P.P τ ∧ ∀ G, IsGeneric P G → ∀ x, x ∈ val G τ ↔
      ∃ ρ ∈ C, val G ρ = x ∧ R (envCons x (val G ∘ ν)) := by
  obtain ⟨φ, -, hφ⟩ := hR.exists_formula
  have hdef := definable2_forces_cons M P φ hν
  let τ := ZFSet.pairSep (fun ρ q ↦ Forces P φ q (envCons ρ ν)) C P.P
  have hτ : τ ∈ M.carrier := pairSep_mem
    ((hdef.reindex (fun | 0 => 1 | _ => 0)).of_iff fun _ _ ↦ Iff.rfl) hC P.P_mem
  refine ⟨τ, hτ, ?_, fun G hG x ↦ ?_⟩
  · refine isName_iff.mpr fun z hz ↦ ?_
    obtain ⟨a, ha, b, hb, rfl, -⟩ := ZFSet.mem_pairSep.mp hz
    exact ⟨a, b, rfl, hb, hCn a ha⟩
  have ht (ρ) (hρ : ρ ∈ C) : R (envCons (val G ρ) (val G ∘ ν)) ↔
      ∃ p ∈ G, Forces P φ p (envCons ρ ν) := by
    have hm (i) : envCons ρ ν i ∈ M.carrier := by
      rcases i with _ | i
      exacts [M.model.trans hC hρ, hν i]
    have hn (i) : IsName P.P (envCons ρ ν i) := by
      rcases i with _ | i
      exacts [hCn ρ hρ, hνn i]
    rw [← truth_lemma hG φ hm hn]
    have he : val G ∘ envCons ρ ν = envCons (val G ρ) (val G ∘ ν) := by
      funext i
      cases i <;> rfl
    rw [← he]
    exact (hφ (M.extend P hG).carrier (M.extend P hG).model.trans _
      fun i ↦ ⟨_, hm i, hn i, rfl⟩).symm
  rw [mem_val]
  constructor
  · rintro ⟨ρ, p, hp, hpG, rfl⟩
    obtain ⟨hρ, -, h⟩ := pair_mem_pairSep.mp hp
    exact ⟨ρ, hρ, rfl, (ht ρ hρ).mpr ⟨p, hpG, h⟩⟩
  · rintro ⟨ρ, hρ, rfl, h⟩
    obtain ⟨p, hpG, h⟩ := (ht ρ hρ).mp h
    exact ⟨ρ, p, pair_mem_pairSep.mpr ⟨hρ, hG.subset hpG, h⟩, hpG, rfl⟩

theorem mem_dom_check {one X x : ZFSet.{u}} : x ∈ dom (check one X) ↔ ∃ y ∈ X, x = check one y := by
  rw [mem_dom]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy, he⟩ := mem_check.mp hb
    exact ⟨y, hy, (ZFSet.pair_inj.mp he).1⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨one, mem_check.mpr ⟨y, hy, rfl⟩⟩

/-- **Separation names on `ω`.** For a bounded formula `R` and fixed parameter names `ν`, one name
evaluates to `{x ∈ ω | R (x, val G ν)}` in every generic extension. -/
theorem exists_sepName_omega {R : (ℕ → ZFSet.{u}) → Prop} (hR : PureDelta0 R)
    {ν : ℕ → ZFSet.{u}} (hν : ∀ i, ν i ∈ M.carrier) (hνn : ∀ i, IsName P.P (ν i)) :
    ∃ τ ∈ M.carrier, IsName P.P τ ∧ ∀ G, IsGeneric P G → ∀ x, x ∈ val G τ ↔
      x ∈ ZFSet.omega ∧ R (envCons x (val G ∘ ν)) := by
  have hw : ZFSet.omega.{u} ∈ M.carrier := TransitiveModel.omega_mem
  have hCn : ∀ τ ∈ dom (check P.one ZFSet.omega), IsName P.P τ := fun τ hτ ↦ by
    obtain ⟨y, -, rfl⟩ := mem_dom_check.mp hτ
    exact isName_check P.one_mem_P y
  obtain ⟨τ, hτ, hτn, h⟩ := exists_sepName M P hR (dom_mem (check_mem P.one_mem hw)) hCn hν hνn
  refine ⟨τ, hτ, hτn, fun G hG x ↦ (h G hG x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, hρ, rfl, hR⟩
    obtain ⟨y, hy, rfl⟩ := mem_dom_check.mp hρ
    rw [val_check hG.one_mem] at hR ⊢
    exact ⟨hy, hR⟩
  · rintro ⟨hx, hR⟩
    exact ⟨check P.one x, mem_dom_check.mpr ⟨x, hx, rfl⟩, val_check hG.one_mem x, hR⟩

end E1154.CTM
