import E1154.CTM.TailThin
import E1154.CTM.TailCanon

/-!
# The trees of the canonical tables (WP3b, for `TailGeneric`)

The tree that the canonical tables (core `TailCanon.lean`) give at a coordinate `ξ` along a
history `y` (`TailThin.coordTree`) is the tree `Tξ` that the reading tables read along `y`
(`coordTree_canon`), when:
* along `y`, the satisfied entries at every height `h` give the nodes of `Tξ` of height
  `≤ h` (this is what WP2's `TreeRead` gives along the generic branches);
* `Tξ` is a tree of codes of options;
* `Tξ` has one successor at the nodes of height `< L ξ` and successor families of width at least
  `2^{B_k/2}` above (activation: a stem, then norms at least `4`).

Search record (26 Dec 2026): `TailThin` (`coordTree`, `rowPath`, `offer_rowPath_congr`), core
`TailCanon` (`canonTables`, `canonOffer_of_good`, `unionVal`, `famAt`). New: the lemmas below.
-/

namespace E1154.CTM.Iterand

open Erdos1154

variable {J : Type} [LinearOrder J] (enc : Finset ℕ → ℕ) (D : CanonData J)

theorem branchNode_rowPath (y : Path J) (ξ : J) (s : List Opt) {k : ℕ} (hk : k ≤ s.length) :
    branchNode enc (rowPath y ξ s) ξ k = (s.take k).map enc := by
  unfold branchNode rowPath
  apply List.ext_getElem
  · simp; omega
  · intro l h1 h2
    simp only [List.getElem_map, List.getElem_range, if_true, List.getElem_take]
    simp only [List.length_map, List.length_range] at h1
    rw [List.getD_eq_getElem _ _ (by omega)]

theorem sat_rowPath (ι : J ↪ ℕ) (y : Path J) (ξ : J) (s : List Opt) (e : TEntry) :
    Sat enc ι ξ (rowPath y ξ s) e ↔ Sat enc ι ξ y e := by
  unfold Sat
  refine forall₂_congr fun r _ => exists_congr fun η => and_congr_right fun _ =>
    and_congr_right fun hlt => forall₂_congr fun l _ => ?_
  simp [rowPath, ne_of_lt hlt]

/-- The read family on a row path, when the reading is correct along `y` up to height `k+1`. -/
theorem readFam_rowPath {ξ : J} {y : Path J} {Tξ : Set (List ℕ)} {k : ℕ}
    (hval : ∀ t : List ℕ, t.length ≤ k + 1 →
      (t ∈ unionVal (Sat enc D.ι ξ y) (D.ent ξ (k + 1)) ↔ t ∈ Tξ))
    (s : List Opt) (hk : k ≤ s.length) :
    readFam enc D ξ k (rowPath y ξ s) = famAt enc ((s.take k).map enc) Tξ k := by
  unfold readFam
  rw [branchNode_rowPath enc y ξ s hk,
    unionVal_congr (Q := Sat enc D.ι ξ y) fun e _ => sat_rowPath enc D.ι y ξ s e]
  ext S
  rw [mem_famAt, mem_famAt]
  refine and_congr_right fun _ => hval _ ?_
  simp <;> omega

variable {enc}

/-- **The tree of the canonical tables is the tree read.** -/
theorem coordTree_canon (ξ : J) (y : Path J) (Tξ : Set (List ℕ))
    (hnil : [] ∈ Tξ) (hpre : ∀ t ∈ Tξ, ∀ s, s <+: t → s ∈ Tξ)
    (hfull : ∀ t ∈ Tξ, ∃ s : List Opt, t = s.map enc ∧ ∀ k (h : k < s.length), s[k] ∈ allOpts k)
    (hval : ∀ k (t : List ℕ), t.length ≤ k + 1 →
      (t ∈ unionVal (Sat enc D.ι ξ y) (D.ent ξ (k + 1)) ↔ t ∈ Tξ))
    (hstem : ∀ s ∈ Tξ, s.length < D.L ξ → (famAt enc s Tξ s.length).card = 1)
    (hnorm : ∀ s ∈ Tξ, D.L ξ ≤ s.length →
      2 ^ (Bk s.length / 2) ≤ wd s.length (famAt enc s Tξ s.length)) :
    coordTree enc (canonTables enc D) ξ y = Tξ := by
  -- at a node of `Tξ`, the offer on a row path is the family of successors in `Tξ`
  have hoff : ∀ (s : List Opt) (k : ℕ), k ≤ s.length → (s.take k).map enc ∈ Tξ →
      (canonTables enc D).offer (ξ, k) (rowPath y ξ s) = famAt enc ((s.take k).map enc) Tξ k := by
    intro s k hk hmem
    have hlen : ((s.take k).map enc).length = k := by simp; omega
    have hr := readFam_rowPath enc D (hval k) s hk
    have h1 := hstem _ hmem
    have h2 := hnorm _ hmem
    rw [hlen] at h1 h2
    rw [canonOffer_of_good enc D (fun h => by rw [hr]; exact h1 h)
      (fun h => by rw [hr]; exact h2 h), hr]
  ext t
  constructor
  · rintro ⟨s, rfl, hs⟩
    have key : ∀ n ≤ s.length, (s.take n).map enc ∈ Tξ := by
      intro n hn
      induction n with
      | zero => simpa using hnil
      | succ n ih =>
        have hn' : n < s.length := by omega
        have hmem := ih hn'.le
        have h1 := hs n hn'
        rw [hoff s n hn'.le hmem, mem_famAt] at h1
        rw [List.take_succ_eq_append_getElem hn', List.map_append]
        simpa using h1.2
    simpa using key s.length le_rfl
  · intro ht
    obtain ⟨s, rfl, hs⟩ := hfull _ ht
    refine ⟨s, rfl, fun k hk => ?_⟩
    have hpk : (s.take k).map enc <+: s.map enc := (List.take_prefix _ _).map enc
    rw [hoff s k hk.le (hpre _ ht _ hpk), mem_famAt]
    refine ⟨hs k hk, hpre _ ht _ ?_⟩
    have : (s.take (k + 1)).map enc <+: s.map enc := (List.take_prefix _ _).map enc
    rw [List.take_succ_eq_append_getElem hk, List.map_append] at this
    simpa using this

end E1154.CTM.Iterand
