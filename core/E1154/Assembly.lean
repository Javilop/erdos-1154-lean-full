import Mathlib
import E1154.Final

/-!
# Theorem 6 from the numerical facts

`conclusion` derives the conclusion of the table lemma for one `Setup` from the
numerical and geometric facts at all groups `ℓ ≥ ℓ₀` (proved in `Numbers.lean`).
-/

open Filter Finset

namespace E1154

open Erdos1154 Erdos1154.Arena

noncomputable section

open Classical in
attribute [local instance] Classical.propDecidable

set_option linter.unusedSectionVars false

theorem le_Nk (k : ℕ) : k ≤ Nk k := by
  have h := ex_ge k
  unfold Nk
  have : ex k < 2 ^ ex k := Nat.lt_two_pow_self
  omega

namespace Setup

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Setup I) (ℓ0 : ℕ)

theorem card_subs (s : ℕ) : (P.subs s).card ≤ P.K * (s + 1) ^ P.K := by
  have hsub : P.subs s ⊆ (range P.K).biUnion fun i => powersetCard i (range s) := by
    intro T hT
    unfold subs at hT
    obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
    exact mem_biUnion.mpr ⟨T.card, mem_range.mpr hT2,
      mem_powersetCard.mpr ⟨mem_powerset.mp hT1, rfl⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ range P.K, (powersetCard i (range s)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range P.K, (s + 1) ^ P.K := by
        apply Finset.sum_le_sum
        intro i hi
        rw [card_powersetCard, card_range]
        calc s.choose i ≤ s ^ i := Nat.choose_le_pow s i
          _ ≤ (s + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ s) i
          _ ≤ (s + 1) ^ P.K := Nat.pow_le_pow_right (Nat.succ_pos s) (mem_range.mp hi).le
    _ = _ := by simp

theorem surv_sub (j : ℕ) (L : List (ℝ × ℝ)) (T : Finset ℕ) : P.surv j L T ⊆ P.meshPairs j := by
  unfold surv; exact filter_subset _ _

variable (hG : ∀ ℓ ≥ ℓ0, P.Good ℓ)

/-- The exceptions of all groups as a plane code. -/
def excCode (n : ℕ) : Finset (ℤ × ℤ) :=
  ((range (n + 1)).filter (ℓ0 ≤ ·)).biUnion fun ℓ =>
    ((P.grp ℓ).filter (P.bs · = n)).biUnion fun j =>
      (P.subs (P.Lfin ℓ0 hG ℓ).length).biUnion fun T =>
        P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)

theorem excCode_exp
    (hMark : ∀ ℓ ≥ ℓ0, ∀ j ∈ P.grp ℓ, ∀ I0 ⊆ P.meshPairs j,
      ((P.Mark j I0).card : ℝ) ≤ 2 ^ (P.b' * P.bs j))
    (hcnt : ∀ ℓ ≥ ℓ0, ∀ n : ℕ, P.Ac * Nk ℓ ≤ n →
      ((n + 1 : ℝ) * P.Jb ℓ * (P.K * (P.cap ℓ + 1) ^ P.K)) * 2 ^ (P.b' * n) ≤ 2 ^ (P.d * n)) :
    HasExponent (P.excCode ℓ0 hG) P.d := by
  intro n _
  have hpos : (0 : ℝ) < n + 1 := by positivity
  -- one group contributes at most `2^{dn}/(n+1)`
  have hone : ∀ ℓ ∈ (range (n + 1)).filter (ℓ0 ≤ ·),
      ((((P.grp ℓ).filter (P.bs · = n)).biUnion fun j =>
        (P.subs (P.Lfin ℓ0 hG ℓ).length).biUnion fun T =>
          P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℝ) ≤
        2 ^ (P.d * n) / (n + 1) := by
    intro ℓ hℓ
    have hℓ0 : ℓ0 ≤ ℓ := (mem_filter.mp hℓ).2
    by_cases hne : ((P.grp ℓ).filter (P.bs · = n)).Nonempty
    · obtain ⟨j0, hj0⟩ := hne
      obtain ⟨hj0g, hj0n⟩ := mem_filter.mp hj0
      have hn : P.Ac * Nk ℓ ≤ n := hj0n ▸ (mem_filter.mp hj0g).2.1
      have hc := hcnt ℓ hℓ0 n hn
      have hlen := P.Lfin_len ℓ0 hG ℓ hℓ0
      have hsubs : ((P.subs (P.Lfin ℓ0 hG ℓ).length).card : ℝ) ≤ P.K * (P.cap ℓ + 1) ^ P.K := by
        have := P.card_subs (P.Lfin ℓ0 hG ℓ).length
        have h2 : (P.Lfin ℓ0 hG ℓ).length + 1 ≤ P.cap ℓ + 1 := by omega
        have h3 : P.K * ((P.Lfin ℓ0 hG ℓ).length + 1) ^ P.K ≤ P.K * (P.cap ℓ + 1) ^ P.K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
        exact_mod_cast this.trans h3
      have hgrp : (((P.grp ℓ).filter (P.bs · = n)).card : ℝ) ≤ P.Jb ℓ := by
        have : ((P.grp ℓ).filter (P.bs · = n)).card ≤ P.Jb ℓ :=
          (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_range _).le)
        exact_mod_cast this
      have hinner : ∀ j ∈ (P.grp ℓ).filter (P.bs · = n),
          (((P.subs (P.Lfin ℓ0 hG ℓ).length).biUnion fun T =>
            P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℝ) ≤
            (P.K * (P.cap ℓ + 1) ^ P.K) * 2 ^ (P.b' * n) := by
        intro j hj
        obtain ⟨hjg, hjn⟩ := mem_filter.mp hj
        calc _ ≤ ((∑ T ∈ P.subs (P.Lfin ℓ0 hG ℓ).length,
              (P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℕ) : ℝ) := by
              exact_mod_cast card_biUnion_le
          _ = ∑ T ∈ P.subs (P.Lfin ℓ0 hG ℓ).length,
              ((P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℝ) := by
              push_cast; rfl
          _ ≤ ∑ _T ∈ P.subs (P.Lfin ℓ0 hG ℓ).length, (2 : ℝ) ^ (P.b' * n) := by
              apply Finset.sum_le_sum
              intro T _
              have := hMark ℓ hℓ0 j hjg _ (P.surv_sub j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)
              rwa [hjn] at this
          _ = (P.subs (P.Lfin ℓ0 hG ℓ).length).card * (2 : ℝ) ^ (P.b' * n) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hsubs (by positivity)
      calc _ ≤ ((∑ j ∈ (P.grp ℓ).filter (P.bs · = n),
            ((P.subs (P.Lfin ℓ0 hG ℓ).length).biUnion fun T =>
              P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℕ) : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ = ∑ j ∈ (P.grp ℓ).filter (P.bs · = n),
            (((P.subs (P.Lfin ℓ0 hG ℓ).length).biUnion fun T =>
              P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℝ) := by
            push_cast; rfl
        _ ≤ ∑ _j ∈ (P.grp ℓ).filter (P.bs · = n),
            ((P.K * (P.cap ℓ + 1) ^ P.K) * (2 : ℝ) ^ (P.b' * n)) := Finset.sum_le_sum hinner
        _ = ((P.grp ℓ).filter (P.bs · = n)).card *
            ((P.K * (P.cap ℓ + 1) ^ P.K) * (2 : ℝ) ^ (P.b' * n)) := by simp
        _ ≤ P.Jb ℓ * ((P.K * (P.cap ℓ + 1) ^ P.K) * (2 : ℝ) ^ (P.b' * n)) :=
            mul_le_mul_of_nonneg_right hgrp (by positivity)
        _ ≤ _ := by
            rw [le_div_iff₀ hpos]
            calc _ = ((n + 1 : ℝ) * P.Jb ℓ * (P.K * (P.cap ℓ + 1) ^ P.K)) * 2 ^ (P.b' * n) := by
                  ring
              _ ≤ _ := hc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [biUnion_empty, card_empty, Nat.cast_zero]
      positivity
  unfold excCode
  calc _ ≤ ((∑ ℓ ∈ (range (n + 1)).filter (ℓ0 ≤ ·),
        (((P.grp ℓ).filter (P.bs · = n)).biUnion fun j =>
          (P.subs (P.Lfin ℓ0 hG ℓ).length).biUnion fun T =>
            P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℕ) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ = ∑ ℓ ∈ (range (n + 1)).filter (ℓ0 ≤ ·),
        ((((P.grp ℓ).filter (P.bs · = n)).biUnion fun j =>
          (P.subs (P.Lfin ℓ0 hG ℓ).length).biUnion fun T =>
            P.Mark j (P.surv j ((P.Lfin ℓ0 hG ℓ).map Prod.fst) T)).card : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ _ℓ ∈ (range (n + 1)).filter (ℓ0 ≤ ·), (2 : ℝ) ^ (P.d * n) / (n + 1) :=
        Finset.sum_le_sum hone
    _ = ((range (n + 1)).filter (ℓ0 ≤ ·)).card * ((2 : ℝ) ^ (P.d * n) / (n + 1)) := by simp
    _ ≤ (n + 1 : ℝ) * ((2 : ℝ) ^ (P.d * n) / (n + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((range (n + 1)).filter (ℓ0 ≤ ·)).card ≤ n + 1 :=
          (card_filter_le _ _).trans (card_range _).le
        exact_mod_cast this
    _ = _ := by field_simp

include hG in
/-- **The final tables for one parameter.** For a parameter `y ∈ Y` that eventually avoids the
exception code (from level `N` on), the explicit final tables `finalT` thin `T` with loss
`epsL` and are never hit after a cutoff. -/
theorem final_props (hJb : ∀ ℓ j, P.bs j < P.Ac * Nk (ℓ + 1) → j < P.Jb ℓ)
    (y : ℝ × ℝ) (hyY : y ∈ P.Y) (N : ℕ)
    (hN : ∀ n ≥ N, ∀ Qd ∈ P.excCode ℓ0 hG n, y ∉ cell2 n Qd)
    (hQ1 : ∀ k ≥ max ℓ0 N, 2 * k ≤ Qk k) :
    let T' := P.finalT (P.Tstar ℓ0 hG) (max ℓ0 N) y hQ1
    Thinning P.T T' ∧ LossBound P.T T' P.epsL ∧
      ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest P.R P.q P.C P.c y x j := by
  intro T'
  set ℓ1 := max ℓ0 N
  have hout : ∀ ℓ ≥ ℓ1, y ∉ P.Exc ℓ ((P.Lfin ℓ0 hG ℓ).map Prod.fst) := by
    intro ℓ hℓ hin
    unfold Exc at hin
    simp only [Set.mem_iUnion] at hin
    obtain ⟨j, hj, T, hT, Qd, hQd, hyQ⟩ := hin
    have hjg := mem_filter.mp hj
    have hn1 : P.Ac * Nk ℓ ≤ P.bs j := hjg.2.1
    have hNk := le_Nk ℓ
    have hAc := P.Ac_pos
    have hℓn : ℓ ≤ P.bs j := le_trans hNk (le_trans (Nat.le_mul_of_pos_left _ hAc) hn1)
    apply hN (P.bs j) (by omega) Qd _ hyQ
    unfold excCode
    refine mem_biUnion.mpr ⟨ℓ, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, ?_⟩
    refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, rfl⟩, ?_⟩
    rw [List.length_map] at hT
    exact mem_biUnion.mpr ⟨T, hT, hQd⟩
  set Ts := P.Tstar ℓ0 hG
  have hA : ∀ ℓ ≥ ℓ1, P.AvoidStart Ts ℓ y := fun ℓ hℓ =>
    P.avoid_final ℓ0 hG ℓ (by omega) y hyY (hout ℓ hℓ)
  refine ⟨?_, ?_, ?_⟩
  · intro μ x S hS
    exact P.Tstar_sub ℓ0 hG μ x ((P.fSub_spec Ts ℓ1 y μ x).1 (mem_keep.mp hS).1)
  · intro μ x _
    have h1 := P.Tstar_loss ℓ0 hG μ x
    have h2 := (P.fOffer_norm Ts ℓ1 y hQ1 μ x).2
    have hQ2 : 2 * Qk μ.2 = 2 ^ (1 + lq μ.2) := by unfold Qk; rw [pow_add]; ring
    calc wd μ.2 (P.T.offer μ x)
        ≤ 2 ^ (2 * lq μ.2 * (P.Pfull μ.2 - 1)) * wd μ.2 (Ts.offer μ x) := h1
      _ ≤ 2 ^ (2 * lq μ.2 * (P.Pfull μ.2 - 1)) * (2 * Qk μ.2 * wd μ.2 (T'.offer μ x)) :=
          Nat.mul_le_mul_left _ h2
      _ = 2 ^ P.epsL μ.2 * wd μ.2 (T'.offer μ x) := by
          rw [hQ2, epsL, ← mul_assoc, ← pow_add]; ring_nf
  · -- the cutoff
    have hex : ∃ j, P.Ac * Nk ℓ1 ≤ P.bs j :=
      ((bucketStart_tendsto P.q_gt_one).eventually_ge_atTop (P.Ac * Nk ℓ1)).exists
    refine ⟨Nat.find hex, fun x hx j hj => ?_⟩
    have hbs : P.Ac * Nk ℓ1 ≤ P.bs j :=
      (Nat.find_spec hex).trans (bucketStart_mono P.q_gt_one hj)
    have hex2 : ∃ ℓ, P.bs j < P.Ac * Nk (ℓ + 1) := by
      refine ⟨P.bs j, ?_⟩
      have := le_Nk (P.bs j + 1)
      have := P.Ac_pos
      calc P.bs j < P.bs j + 1 := Nat.lt_succ_self _
        _ ≤ Nk (P.bs j + 1) := le_Nk _
        _ ≤ _ := Nat.le_mul_of_pos_left _ P.Ac_pos
    set ℓ := Nat.find hex2 with hℓdef
    have hspec : P.bs j < P.Ac * Nk (ℓ + 1) := Nat.find_spec hex2
    have hmin : ∀ m < ℓ, ¬ P.bs j < P.Ac * Nk (m + 1) := fun m hm => Nat.find_min hex2 hm
    clear_value ℓ
    have hℓ1 : ℓ1 ≤ ℓ := by
      by_contra hc
      push Not at hc
      have h1 := hspec
      have h2 : Nk (ℓ + 1) ≤ Nk ℓ1 := Nk_mono (by omega)
      have h3 : P.Ac * Nk (ℓ + 1) ≤ P.Ac * Nk ℓ1 := Nat.mul_le_mul_left _ h2
      omega
    have hlo : P.Ac * Nk ℓ ≤ P.bs j := by
      by_cases h0 : ℓ = 0
      · have : ℓ1 = 0 := by omega
        rw [h0, ← this]; exact hbs
      · have := hmin (ℓ - 1) (by omega)
        rw [show ℓ - 1 + 1 = ℓ by omega] at this
        omega
    have hjg : j ∈ P.grp ℓ := by
      unfold grp
      exact mem_filter.mpr ⟨mem_range.mpr (hJb ℓ j hspec), hlo, hspec⟩
    intro hhit
    exact P.final_avoid Ts ℓ1 y hQ1 ℓ hℓ1 (hA ℓ hℓ1) x hx ⟨j, hjg, hhit⟩

include hG in
/-- **Theorem 6 for one setup**, from the numerical facts, when the exception code is one of
the available codes. -/
theorem conclusion (hQ : ∀ k ≥ ℓ0, 2 * k ≤ Qk k)
    (hMark : ∀ ℓ ≥ ℓ0, ∀ j ∈ P.grp ℓ, ∀ I0 ⊆ P.meshPairs j,
      ((P.Mark j I0).card : ℝ) ≤ 2 ^ (P.b' * P.bs j))
    (hcnt : ∀ ℓ ≥ ℓ0, ∀ n : ℕ, P.Ac * Nk ℓ ≤ n →
      ((n + 1 : ℝ) * P.Jb ℓ * (P.K * (P.cap ℓ + 1) ^ P.K)) * 2 ^ (P.b' * n) ≤ 2 ^ (P.d * n))
    (hLO : LittleO P.epsL)
    (hJb : ∀ ℓ j, P.bs j < P.Ac * Nk (ℓ + 1) → j < P.Jb ℓ)
    (hcodes : P.excCode ℓ0 hG ∈ P.codes) :
    ∃ y ∈ P.Y, ∃ T' : Tables I, Thinning P.T T' ∧ (∃ ε, LittleO ε ∧ LossBound P.T T' ε) ∧
      ∃ q > (1 : ℝ), ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁, ¬ HitTest P.R q P.C P.c y x j := by
  -- a parameter outside the limsup of the exceptions
  have hexp := P.excCode_exp ℓ0 hG hMark hcnt
  obtain ⟨y, hyY, hyL⟩ := Set.not_subset.mp (P.hYd _ hcodes hexp)
  have hyL' : ∃ N, ∀ n ≥ N, ∀ Qd ∈ P.excCode ℓ0 hG n, y ∉ cell2 n Qd := by
    by_contra hc
    push Not at hc
    exact hyL hc
  obtain ⟨N, hN⟩ := hyL'
  have hQ1 : ∀ k ≥ max ℓ0 N, 2 * k ≤ Qk k := fun k hk => hQ k (by omega)
  obtain ⟨h1, h2, h3⟩ := P.final_props ℓ0 hG hJb y hyY N hN hQ1
  exact ⟨y, hyY, _, h1, ⟨P.epsL, hLO, h2⟩, P.q, P.q_gt_one, h3⟩

end Setup

end

end E1154
