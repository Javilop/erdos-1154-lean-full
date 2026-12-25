import Mathlib
import TopologyByExample.Forcing.FiniteNorm.Definable
import E1154.CTM.RealsArith
import E1154.CTM.AssemblyUnion

/-!
# The codes of the translates of a slalom set belong to the model (WP1, for WP3)

`zcode S K` (`AssemblyUnion`) puts at the level `N_k = 2^{e_k}`, for `k ≥ K`, the words of
`S_k` shifted by `z · 2^{N_k}` for the integers `z ∈ [-k, k]`. Membership in its graph is a
formula in the graph of `S` with natural-number arithmetic only (`mem_lineGraph_zcode`): the
integer `z` is a difference `z₁ - z₂` with `z₁, z₂ ≤ k`, and `e_k` is primitive recursive
(`nat_primrec_ex`). topology-by-example's `rdef` then puts the graph in every transitive model
containing `S` (`zcodeIn`).

**Search record (25 Dec 2026).** topology-by-example@`bc1c08a`: `FiniteNorm.Definable`
(`Term.primrec`), `FilterMiller.Calculus` (`rdef`, `Term.natPair`). Mathlib: `Primrec.nat_rec₁`,
`Nat.Primrec.pow`. Nothing on this paper's codes.
-/

open Set

universe u

namespace E1154.CTM

open TopologyByExample.Forcing TopologyByExample.Forcing.FilterMiller Erdos1154

noncomputable section

/-! ## Sets of pairs as sets of their numbers -/

/-- A set of pairs as the set of their numbers (`Coded` numbering of pairs). -/
def flatP (T : Set (ℕ × ℕ)) : Set ℕ := {m | (Coded.dec m : ℕ × ℕ) ∈ T}

theorem st_flatP (T : Set (ℕ × ℕ)) : st.{u} (flatP T) = st.{u} T := rfl

theorem rd_st_flatP (T : Set (ℕ × ℕ)) : rd ℕ (st.{u} T) = flatP T := by
  rw [← st_flatP, rd_st]

theorem pair_mem_flatP {T : Set (ℕ × ℕ)} {a b : ℕ} : Nat.pair a b ∈ flatP T ↔ (a, b) ∈ T := by
  show ((Nat.pair a b).unpair.1, (Nat.pair a b).unpair.2) ∈ T ↔ _
  simp only [Nat.unpair_pair]

/-! ## The exponents `e_k` are primitive recursive -/

theorem nat_primrec_ex : Nat.Primrec ex := by
  have hpow : Primrec₂ (fun _ e : ℕ => 2 ^ e) :=
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.snd).to₂
  have h : Primrec (fun t => Nat.rec (motive := fun _ => ℕ) 16 (fun _ e => 2 ^ e) t) :=
    Primrec.nat_rec₁ 16 hpow
  refine Primrec.nat_iff.mp (h.of_eq fun n => ?_)
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih

theorem term_ex {N : Set ZFSet.{u}} [TransitiveModel N] {t : (ℕ → ZFSet.{u}) → ℕ}
    (ht : Term N t) : Term N (fun ρ => ex (t ρ)) :=
  Term.primrec nat_primrec_ex ht

/-! ## The graph of `zcode S K` in natural-number arithmetic -/

theorem mem_lineGraph_zcode {S : ℕ → Finset ℕ} {K n a b : ℕ} :
    (n, a, b) ∈ lineGraph (zcode S K) ↔ ∃ k : ℕ, 2 ^ ex k = n ∧ K ≤ k ∧
      ∃ w : ℕ, Nat.pair k w ∈ flatP (slalomGraph S) ∧ ∃ z1 z2 : ℕ, z1 ≤ k ∧ z2 ≤ k ∧
        a + z2 * 2 ^ n = b + w + z1 * 2 ^ n := by
  show ((a : ℤ) - b) ∈ zcode S K n ↔ _
  constructor
  · intro h
    unfold zcode at h
    split_ifs at h with h1 h2
    · obtain ⟨⟨w, z⟩, hwz, he⟩ := Finset.mem_image.mp h
      rw [Finset.mem_product, Finset.mem_Icc] at hwz
      dsimp only at he
      have hk : Nk (Nat.find h1) = n := Nat.find_spec h1
      refine ⟨Nat.find h1, hk, h2, w, pair_mem_flatP.mpr hwz.1, z.toNat, (-z).toNat,
        by omega, by omega, ?_⟩
      have hz := Int.toNat_sub_toNat_neg z
      have key : (a : ℤ) + ((-z).toNat : ℤ) * 2 ^ n = b + w + (z.toNat : ℤ) * 2 ^ n := by
        linear_combination (-1 : ℤ) * he - (2 : ℤ) ^ n * hz
      exact_mod_cast key
    · simp only [Finset.notMem_empty] at h
    · simp only [Finset.notMem_empty] at h
  · rintro ⟨k, rfl, hK, w, hw, z1, z2, h1, h2, he⟩
    show ((a : ℤ) - b) ∈ zcode S K (Nk k)
    rw [zcode_Nk S hK, Finset.mem_image]
    refine ⟨(w, (z1 : ℤ) - z2), Finset.mem_product.mpr ⟨pair_mem_flatP.mp hw,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    have he' := congrArg (Nat.cast : ℕ → ℤ) he
    push_cast at he'
    show (w : ℤ) + ((z1 : ℤ) - z2) * 2 ^ (2 ^ ex k) = a - b
    linear_combination (-1 : ℤ) * he'

/-! ## The codes belong to every model containing the slalom -/

variable {N : Set ZFSet.{u}} [TransitiveModel N]

/-- The codes `zcode S K` belong to every transitive model containing the slalom `S`. -/
theorem zcodeIn {S : ℕ → Finset ℕ} (hS : SlalomIn N S) (K : ℕ) : LineCodeIn N (zcode S K) := by
  have hT : STerm N (fun ρ : ℕ → ZFSet.{u} => {x : ℕ | ∃ n a b : ℕ,
      x = Nat.pair n (Nat.pair a b) ∧ ∃ k : ℕ, 2 ^ ex k = n ∧ K ≤ k ∧
        ∃ w : ℕ, Nat.pair k w ∈ rd ℕ (ρ 0) ∧ ∃ z1 z2 : ℕ, z1 ≤ k ∧ z2 ≤ k ∧
          a + z2 * 2 ^ n = b + w + z1 * 2 ^ n}) := by
    rdef [Term.natPair, term_ex]
  have h := STerm.real_of hT (ρ := fun _ => st.{u} (slalomGraph S)) (fun _ => hS)
  simp only [rd_st_flatP] at h
  show Real N (lineGraph (zcode S K))
  refine real_flat_iff.mp ?_
  rw [flat_eq (fun n a b => mem_lineGraph_zcode)]
  exact h

end

end E1154.CTM
