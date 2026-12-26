import E1154.CTM.CodedThin
import E1154.CTM.AssemblyRows

/-!
# `GoodThinQ` on row codes (WP3b)

The dense set of Proposition `tail` is the set of conditions forcing the generic tail path
through a good thinning (`AssemblyQ.GoodThinQ`), so it is definable over a model as soon as
each clause of `GoodThinQ` is arithmetical in the row codes of the two table systems and the
codes of the parameters, uniformly in the oracles. This file gives the three clauses on codes:

* `ThinC`: `Thinning T T'`, read on the two row codes (`thinC_iff`, `arith_thinC`);
* `LossC`: `∃ ε, LittleO ε ∧ LossBound T T' ε` (`lossC_iff`, `arith_lossC`). A loss bound
  exists at every level (`lossAt_bound`: `e = B_k + 1` works, since every family has norm at
  most `2^{B_k} + 1` and offers have positive norm), so the existence of `ε` is the statement
  `∀ d > 0, ∃ K, ∀ k ≥ K, ∃ e, d e ≤ B_k ∧ (the loss at level k is at most e)`
  (`littleO_lossBound_iff`);
* `NoHitC`: no legal path of `T'` passes the hit test from bucket `j₁` on, for a rational
  ratio `q = qn / qd` and a rational constant `C = Cn / Cd` (`noHitC_iff`, `arith_noHitC`,
  uniformly in `(qn, qd, Cn, Cd, j₁)`). The clause `∃ q : ℚ, 1 < q ∧ ∃ j₁, ...` of
  `GoodThinQ` is `∃ qn qd j₁, 0 < qd < qn ∧ NoHitC ...` (`exists_noHitC_iff`,
  `arith_exists_noHitC`).

"Every legal path of a table system has a property read on a finite set `s`" becomes, by
Lemma C (`AssemblyRows.exists_legal_extension`), "every legal coded row on the closure of `s`
has it". On codes the closure is the least closed list (`CodedClosure.LeastC`) and a legal row
is a functional piece whose keys cover the list and whose values lie in the families read in
the row code (`rowsC_iff`). For the loss the closure is that of the dependencies of the move
in both systems, for the hit test that of the moves read by the digits below the precision.

Oracles: `0` row code of `T` (for the loss and the thinning) or of `T'` (for the hit test),
`1` digit code of the reading, `2`, `3` cuts of `y`, `4` line graph, `6` the range of `ι`,
`7` row code of `T'` (for the loss and the thinning), as in `CodedClosure` and `CodedThin`.

Search record (26 Dec 2026): WP5's `CodedClosure` (`EssC`, `depC_iff'`, `digDepC_iff`,
`LeastC`, `leastC_iff`, `arith_leastC`, `arith_essC`, `arith_functional`), `CodedThin`
(`ValidC`, `validC_iff`, `assigned_of_mem_keys`, `mem_keys_of_assigned`), `CodedGame`
(`Functional`, `overlay`, `cons_overlay`, `functional_restr`), `CodedTest` (`HitData`,
`hitC`, `hitC_iff`, `wR`, `wL`, `upC`, `lowC`, `arith_wordC`, `arith_aboveC`), `RowCode`
(`rowCode`, `olook_rowCode_deps`, `arith_olook'`), `FinCode` (`arith_wd'`, `ArithOn.fsub`),
`AssemblyRows` (`exists_legal_extension`, `DeterminedBy`, `hitTest_determined`,
`mem_allOpts_of_isOpt`). WP5's coded games (`CodedGame`, `CodedThin`, `CodedFinalT`) code the
game of a group, not a universal statement over legal rows, so the legal-row form is new; the
hit test is WP5's `hitC` for the data `qData`, whose arithmeticity is reproved uniformly in
the ratio and the constant (`arith_hitQ`). `RowCodeGen` is not imported: its
`mem_rowCode_iff` has the same name as `CodedClosure.mem_rowCode_iff`.
-/

namespace E1154.CTM

open Encodable E1154 Erdos1154

/-! ## Codes of families -/

theorem fdec_gcode (G : Finset Opt) : fdec (gcode G) = G.image fcode := by
  rw [gcode, fdec_fcode]

theorem mem_fdec_gcode {G : Finset Opt} {s : ℕ} : s ∈ fdec (gcode G) ↔ fdec s ∈ G := by
  rw [← mem_gdec', gdec_gcode]

theorem fdec_gcode_subset {G G' : Finset Opt} :
    fdec (gcode G') ⊆ fdec (gcode G) ↔ G' ⊆ G := by
  rw [fdec_gcode, fdec_gcode]
  exact Finset.image_subset_image_iff fcode_injective

section Rows

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

omit [WellFoundedLT I] in
/-- A member of a row code gives the value of the offer on every consistent path. -/
theorem rowCode_val {T : Tables I} {m : ℕ} {a : Asg} {F : ℕ}
    (h : Nat.pair (encode (m, a)) F ∈ rowCode ι T) :
    ∃ μ, mcode ι μ = m ∧ ∀ x, Cons ι a x → gcode (T.offer μ x) = F := by
  obtain ⟨μ, a', F', he, hF⟩ := h
  obtain ⟨h1, rfl⟩ := Nat.pair_eq_pair.mp he
  obtain ⟨h2, rfl⟩ := Prod.ext_iff.mp (encode_injective h1)
  exact ⟨μ, h2.symm, hF⟩

/-! ## Thinning on codes -/

/-- `Thinning T T'` on codes: oracle `0` is the row code of `T`, oracle `7` that of `T'`. -/
def ThinC (O : Oracle) (_ : ℕ) : Prop :=
  ∀ m : ℕ, ∀ a : Asg, Functional a → ∀ F F' : ℕ, Nat.pair (encode (m, a)) F ∈ O 0 →
    Nat.pair (encode (m, a)) F' ∈ O 7 → fdec F' ⊆ fdec F

/-- **Thinning on codes.** -/
theorem thinC_iff (T T' : Tables I) {O : Oracle} (hO0 : O 0 = rowCode ι T)
    (hO7 : O 7 = rowCode ι T') : ThinC O 0 ↔ Thinning T T' := by
  constructor
  · intro h μ x
    set a := restr ι x ((deps T μ ∪ deps T' μ).toList)
    have hcov : ∀ ν ∈ deps T μ ∪ deps T' μ, Assigned ι a ν := fun ν hν =>
      assigned_restr ι (Finset.mem_toList.mpr hν)
    have hx : Cons ι a x := cons_restr ι x _
    have h1 : Nat.pair (encode (mcode ι μ, a)) (gcode (T.offer μ x)) ∈ O 0 := by
      rw [hO0]
      refine ⟨μ, a, _, rfl, fun x' hx' => ?_⟩
      rw [deps_eq T μ x' x fun ν hν =>
        eq_of_cons ι hx' hx (hcov ν (Finset.mem_union_left _ hν))]
    have h2 : Nat.pair (encode (mcode ι μ, a)) (gcode (T'.offer μ x)) ∈ O 7 := by
      rw [hO7]
      refine ⟨μ, a, _, rfl, fun x' hx' => ?_⟩
      rw [deps_eq T' μ x' x fun ν hν =>
        eq_of_cons ι hx' hx (hcov ν (Finset.mem_union_right _ hν))]
    exact fdec_gcode_subset.mp (h _ a (functional_restr ι x _) _ _ h1 h2)
  · intro h m a hf F F' h1 h2
    rw [hO0] at h1
    rw [hO7] at h2
    obtain ⟨μ, rfl, hF⟩ := rowCode_val ι h1
    obtain ⟨μ', he, hF'⟩ := rowCode_val ι h2
    obtain rfl := mcode_injective ι he
    have hx := cons_overlay ι (x₀ := fun _ => ∅) hf
    rw [← hF _ hx, ← hF' _ hx]
    exact fdec_gcode_subset.mpr (h μ' _)

/-! ## Legal rows on closures, on codes -/

/-- `n` codes a move essential for the row at the move with code `m` in the row code `O i`. -/
def EssAt (i : ℕ) (O : Oracle) (m n : ℕ) : Prop := EssC (O i) (fun a => encode (m, a)) n

theorem essAt_iff (T : Tables I) {i : ℕ} {O : Oracle} (hO : O i = rowCode ι T) (μ : Move I)
    (n : ℕ) : EssAt i O (mcode ι μ) n ↔ ∃ ν, mcode ι ν = n ∧ ν ∈ deps T μ :=
  depC_iff ι T (O := fun _ => O i) hO μ n

theorem essAt_iff' (T : Tables I) {i : ℕ} {O : Oracle} (hO : O i = rowCode ι T) (m n : ℕ) :
    EssAt i O m n ↔ ∃ μ ν, mcode ι μ = m ∧ mcode ι ν = n ∧ ν ∈ deps T μ :=
  depC_iff' ι T (O := fun _ => O i) hO m n

/-- `V` lists the codes of the closure of the sources under the dependencies read in the row
code `O i`. -/
def ClListC (src : ℕ → Prop) (i : ℕ) (O : Oracle) (V : List ℕ) : Prop :=
  ∀ n, n ∈ V ↔ LeastC src (EssAt i O) n

/-- `b` is a legal coded row on the codes `V` for the row code `O i`: functional, with keys
covering `V`, and at every key in `V` a value in the family read in the row code. -/
def LegalRowC (i : ℕ) (O : Oracle) (V : List ℕ) (b : Asg) : Prop :=
  Functional b ∧ (∀ n, n ∈ V → n ∈ b.map Prod.fst) ∧
    ∀ p, p ∈ b → p.1 ∈ V → p.2 ∈ fdec (olook (O i) (encode (p.1, b)))

/-- **Lemma C on codes.** Every legal path has a property read on `s` iff every legal coded
row on the closure of `s` passes its coded form. -/
theorem rowsC_iff (T : Tables I) {i : ℕ} {O : Oracle} (hO : O i = rowCode ι T)
    (s : Finset (Move I)) {src : ℕ → Prop} (hsrc : ∀ m, src m ↔ ∃ μ ∈ s, mcode ι μ = m)
    (Φ : Path I → Prop) (hΦ : DeterminedBy s Φ) (test : Asg → Prop)
    (htest : ∀ b x, Cons ι b x → (∀ ν ∈ cl T s, Assigned ι b ν) → (test b ↔ Φ x)) :
    (∀ x, T.Legal x → Φ x) ↔ ∀ V, ClListC src i O V → ∀ b, LegalRowC i O V b → test b := by
  have hleast : ∀ m, LeastC src (EssAt i O) m ↔ ∃ μ ∈ cl T s, mcode ι μ = m :=
    leastC_iff ι T s hsrc (essAt_iff' ι T hO)
  constructor
  · rintro h V hV b ⟨hf, hcovV, hleg⟩
    set z : Path I := overlay ι (fun _ => ∅) b
    have hz : Cons ι b z := cons_overlay ι hf
    have hcov : ∀ ν ∈ cl T s, Assigned ι b ν := fun ν hν =>
      assigned_of_mem_keys ι (hcovV _ ((hV _).mpr ((hleast _).mpr ⟨ν, hν, rfl⟩)))
    have hlegal : LegalOn T (cl T s) z := by
      intro ν hν
      obtain ⟨s', hs'⟩ := hcov ν hν
      have h1 := hleg _ hs' ((hV _).mpr ((hleast _).mpr ⟨ν, hν, rfl⟩))
      dsimp only at h1
      rw [hO, olook_rowCode_deps ι T hz fun ρ hρ => hcov ρ (deps_sub_cl T s hν hρ)] at h1
      have h2 : fcode (z ν) = s' := hz _ hs' ν rfl
      rw [← h2, mem_fdec_gcode, fdec_fcode] at h1
      exact h1
    obtain ⟨x, hx, hxz⟩ := exists_legal_extension T s hlegal
    exact (htest b z hz hcov).mpr ((hΦ x z fun μ hμ => hxz μ (subset_cl T s hμ)).mp (h x hx))
  · intro h x hx
    set b := restr ι x (cl T s).toList
    have hb : Cons ι b x := cons_restr ι x _
    have hcov : ∀ ν ∈ cl T s, Assigned ι b ν := fun ν hν =>
      assigned_restr ι (Finset.mem_toList.mpr hν)
    refine (htest b x hb hcov).mp (h ((cl T s).toList.map (mcode ι)) (fun n => ?_) b
      ⟨functional_restr ι x _, ?_, ?_⟩)
    · rw [hleast, List.mem_map]
      simp only [Finset.mem_toList]
    · intro n hn
      obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hn
      exact mem_keys_of_assigned ι (hcov ν (Finset.mem_toList.mp hν))
    · intro p hp _
      obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hp
      dsimp only
      rw [hO, olook_rowCode_deps ι T hb fun ρ hρ =>
        hcov ρ (deps_sub_cl T s (Finset.mem_toList.mp hν) hρ)]
      rw [mem_fdec_gcode, fdec_fcode]
      exact hx ν

/-! ## The loss of a thinning on codes -/

/-- The loss at level `k` is at most `e` at every move of level `k`, on every legal path of
`T'`. -/
def LossAt (T T' : Tables I) (k e : ℕ) : Prop :=
  ∀ μ : Move I, μ.2 = k → ∀ x, T'.Legal x → wd k (T.offer μ x) ≤ 2 ^ e * wd k (T'.offer μ x)

omit [WellFoundedLT I] in
/-- A loss bound exists at every level. -/
theorem lossAt_bound (T T' : Tables I) (k : ℕ) : LossAt T T' k (Bk k + 1) := by
  rintro μ rfl x -
  have h1 : wd μ.2 (T.offer μ x) ≤ 2 ^ Bk μ.2 + 1 := by
    rw [← wd_allOpts]
    exact wdU_mono (boundedIn_opts fun S hS => (Finset.mem_filter.mp hS).2)
      fun S hS => mem_allOpts_of_isOpt (T.isOpt μ x S hS)
  have h2 := wd_pos_offer T' μ x
  have h3 : 2 ^ Bk μ.2 + 1 ≤ 2 ^ (Bk μ.2 + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := Bk μ.2)
    omega
  calc wd μ.2 (T.offer μ x) ≤ 2 ^ (Bk μ.2 + 1) * 1 := by omega
    _ ≤ 2 ^ (Bk μ.2 + 1) * wd μ.2 (T'.offer μ x) := Nat.mul_le_mul_left _ h2

omit [WellFoundedLT I] in
/-- **The loss clause level by level.** -/
theorem littleO_lossBound_iff (T T' : Tables I) :
    (∃ ε, LittleO ε ∧ LossBound T T' ε) ↔
      ∀ d, 0 < d → ∃ K, ∀ k, K ≤ k → ∃ e, d * e ≤ Bk k ∧ LossAt T T' k e := by
  classical
  constructor
  · rintro ⟨ε, hε, hL⟩ d hd
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hε d hd)
    refine ⟨K, fun k hk => ⟨ε k, hK k hk, fun μ hμ x hx => ?_⟩⟩
    subst hμ
    exact hL μ x hx
  · intro h
    have hex : ∀ k, ∃ e, LossAt T T' k e := fun k => ⟨_, lossAt_bound T T' k⟩
    refine ⟨fun k => Nat.find (hex k), fun d hd => ?_,
      fun μ x hx => Nat.find_spec (hex μ.2) μ rfl x hx⟩
    obtain ⟨K, hK⟩ := h d hd
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    obtain ⟨e, he, hLe⟩ := hK k hk
    exact le_trans (Nat.mul_le_mul_left d (Nat.find_min' (hex k) hLe)) he

/-- The loss test at the move with code `m` on the coded row `b` (oracles `0` and `7`). -/
def LossTestC (O : Oracle) (k e m : ℕ) (b : Asg) : Prop :=
  ∃ F₁ F₂, olook (O 0) (encode (m, b)) = F₁ ∧ olook (O 7) (encode (m, b)) = F₂ ∧
    ∃ w₁ w₂, wd k (gdec F₁) = w₁ ∧ wd k (gdec F₂) = w₂ ∧ w₁ ≤ 2 ^ e * w₂

/-- The sources of the closure for the loss at the move with code `m`: its dependencies in
both systems. -/
def LossSrcC (O : Oracle) (m n : ℕ) : Prop := EssAt 0 O m n ∨ EssAt 7 O m n

/-- `LossAt` on codes. -/
def LossAtC (O : Oracle) (k e : ℕ) : Prop :=
  ∀ m, (Nat.unpair m).2 = k → ValidC O m → ∀ V, ClListC (LossSrcC O m) 7 O V →
    ∀ b, LegalRowC 7 O V b → LossTestC O k e m b

/-- `∃ ε, LittleO ε ∧ LossBound T T' ε` on codes. -/
def LossC (O : Oracle) (_ : ℕ) : Prop :=
  ∀ d, 0 < d → ∃ K, ∀ k, K ≤ k → ∃ e, d * e ≤ Bk k ∧ LossAtC O k e

theorem lossAtC_iff (T T' : Tables I) {O : Oracle} (hO0 : O 0 = rowCode ι T)
    (hO7 : O 7 = rowCode ι T') (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) (k e : ℕ) :
    LossAtC O k e ↔ LossAt T T' k e := by
  have key : ∀ μ : Move I,
      (∀ x, T'.Legal x → wd μ.2 (T.offer μ x) ≤ 2 ^ e * wd μ.2 (T'.offer μ x)) ↔
        ∀ V, ClListC (LossSrcC O (mcode ι μ)) 7 O V → ∀ b, LegalRowC 7 O V b →
          LossTestC O μ.2 e (mcode ι μ) b := by
    intro μ
    refine rowsC_iff ι T' hO7 (deps T μ ∪ deps T' μ) (src := LossSrcC O (mcode ι μ))
      (fun n => ?_) (fun x => wd μ.2 (T.offer μ x) ≤ 2 ^ e * wd μ.2 (T'.offer μ x)) ?_
      (LossTestC O μ.2 e (mcode ι μ)) ?_
    · unfold LossSrcC
      rw [essAt_iff ι T hO0, essAt_iff ι T' hO7]
      simp only [Finset.mem_union]
      constructor
      · rintro (⟨ν, rfl, h⟩ | ⟨ν, rfl, h⟩)
        exacts [⟨ν, Or.inl h, rfl⟩, ⟨ν, Or.inr h, rfl⟩]
      · rintro ⟨ν, (h | h), rfl⟩
        exacts [Or.inl ⟨ν, rfl, h⟩, Or.inr ⟨ν, rfl, h⟩]
    · intro x y hxy
      dsimp only
      rw [deps_eq T μ x y fun ν hν => hxy ν (Finset.mem_union_left _ hν),
        deps_eq T' μ x y fun ν hν => hxy ν (Finset.mem_union_right _ hν)]
    · intro b x hb hcov
      have hs := subset_cl T' (deps T μ ∪ deps T' μ)
      unfold LossTestC
      rw [hO0, hO7, olook_rowCode_deps ι T hb fun ν hν =>
          hcov ν (hs (Finset.mem_union_left _ hν)),
        olook_rowCode_deps ι T' hb fun ν hν => hcov ν (hs (Finset.mem_union_right _ hν))]
      constructor
      · rintro ⟨_, _, rfl, rfl, _, _, rfl, rfl, h⟩
        rwa [gdec_gcode, gdec_gcode] at h
      · intro h
        exact ⟨_, _, rfl, rfl, _, _, rfl, rfl, by rwa [gdec_gcode, gdec_gcode]⟩
  constructor
  · intro h μ hμ x hx
    subst hμ
    exact (key μ).mpr (h (mcode ι μ) (mcode_level ι μ) ((validC_iff ι hO6 _).mpr ⟨μ, rfl⟩))
      x hx
  · intro h m hm hv V hV b hb
    obtain ⟨μ, rfl⟩ := (validC_iff ι hO6 _).mp hv
    rw [mcode_level] at hm
    subst hm
    exact (key μ).mp (h μ rfl) V hV b hb

/-- **The loss clause on codes.** -/
theorem lossC_iff (T T' : Tables I) {O : Oracle} (hO0 : O 0 = rowCode ι T)
    (hO7 : O 7 = rowCode ι T') (hO6 : ∀ m, m ∈ O 6 ↔ ∃ i, ι i = m) :
    LossC O 0 ↔ ∃ ε, LittleO ε ∧ LossBound T T' ε := by
  rw [littleO_lossBound_iff]
  unfold LossC
  simp only [lossAtC_iff ι T T' hO0 hO7 hO6]

end Rows

/-! ## Arithmeticity of the thinning and loss clauses -/

section Arith

theorem arith_thinC : ArithOn fun O (n : ℕ) => ThinC O n := by
  have hf : ∀ {β : Type} [Primcodable β] {a : β → Asg}, Primrec a →
      ArithOn fun (_ : Oracle) x => Functional (a x) := fun ha => arith_functional.comp ha
  unfold ThinC
  arith [hf, ArithOn.fsub]

theorem arith_essAt (i : ℕ) : ArithOn fun O (p : ℕ × ℕ) => EssAt i O p.1 p.2 := arith_essC i

theorem arith_clListC {α : Type} [Primcodable α] {src : Oracle → α → ℕ → Prop} (i : ℕ)
    (hs : ArithOn fun O (p : α × ℕ) => src O p.1 p.2) :
    ArithOn fun O (p : α × List ℕ) => ClListC (src O p.1) i O p.2 := by
  have hl := arith_leastC (src := src) (edge := fun O _ k n => EssAt i O k n) hs
    ((arith_essAt i).comp Primrec.snd)
  unfold ClListC
  refine ArithOn.all (ArithOn.iff (ArithOn.listMem Primrec.snd (Primrec.snd.comp Primrec.fst))
    ?_)
  exact hl.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem arith_olookMem (i : ℕ) :
    ArithOn fun O (q : ℕ × ℕ × Asg) => q.1 ∈ fdec (olook (O i) (encode (q.2.1, q.2.2))) := by
  have : ArithOn fun O (q : ℕ × ℕ × Asg) =>
      ∃ F, olook (O i) (encode (q.2.1, q.2.2)) = F ∧ q.1 ∈ fdec F := by
    arith [arith_olook', ArithOn.fmem]
  exact this.of_iff fun _ _ => ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

theorem arith_legalRowC (i : ℕ) :
    ArithOn fun O (p : List ℕ × Asg) => LegalRowC i O p.1 p.2 := by
  have hm0 : Primrec fun a : Asg => a.map Prod.fst :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd)
  unfold LegalRowC
  refine ArithOn.and (arith_functional.comp Primrec.snd) (ArithOn.and ?_ ?_)
  · refine ArithOn.all (ArithOn.imp ?_ ?_)
    · exact ArithOn.listMem Primrec.snd (Primrec.fst.comp Primrec.fst)
    · exact ArithOn.listMem Primrec.snd (hm0.comp (Primrec.snd.comp Primrec.fst))
  · refine ArithOn.all (ArithOn.imp ?_ (ArithOn.imp ?_ ?_))
    · exact ArithOn.listMem Primrec.snd (Primrec.snd.comp Primrec.fst)
    · exact ArithOn.listMem (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
    · exact (arith_olookMem i).comp
        (f := fun q : (List ℕ × Asg) × ℕ × ℕ => (q.2.2, q.2.1, q.1.2))
        (Primrec.pair (Primrec.snd.comp Primrec.snd)
          (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))

theorem arith_lossTestC :
    ArithOn fun O (q : ℕ × ℕ × ℕ × Asg) => LossTestC O q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hk : Primrec fun z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ => z.1.1 :=
    Primrec.fst.comp Primrec.fst
  have he : Primrec fun z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ => z.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hkey : Primrec fun z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ =>
      encode (z.1.2.2.1, z.1.2.2.2) :=
    Primrec.encode.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.fst))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hF₁ : Primrec fun z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hF₂ : Primrec fun z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw₁ : Primrec fun z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ => z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hw₂ : Primrec fun z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ => z.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h : ArithOn fun O (z : (ℕ × ℕ × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ) =>
      olook (O 0) (encode (z.1.2.2.1, z.1.2.2.2)) = z.2.1 ∧
        olook (O 7) (encode (z.1.2.2.1, z.1.2.2.2)) = z.2.2.1 ∧
          wd z.1.1 (gdec z.2.1) = z.2.2.2.1 ∧ wd z.1.1 (gdec z.2.2.1) = z.2.2.2.2 ∧
            z.2.2.2.1 ≤ 2 ^ z.1.2.1 * z.2.2.2.2 :=
    (arith_olook' hkey hF₁).and ((arith_olook' hkey hF₂).and ((arith_wd' hk hF₁ hw₁).and
      ((arith_wd' hk hF₂ hw₂).and (ArithOn.le hw₁
        (Primrec.nat_mul.comp (primrec_pow2' he) hw₂)))))
  refine (ArithOn.ex (P := fun O (q : ℕ × ℕ × ℕ × Asg) (t : ℕ × ℕ × ℕ × ℕ) =>
      olook (O 0) (encode (q.2.2.1, q.2.2.2)) = t.1 ∧
        olook (O 7) (encode (q.2.2.1, q.2.2.2)) = t.2.1 ∧
          wd q.1 (gdec t.1) = t.2.2.1 ∧ wd q.1 (gdec t.2.1) = t.2.2.2 ∧
            t.2.2.1 ≤ 2 ^ q.2.1 * t.2.2.2) h).of_iff fun O q => ?_
  unfold LossTestC
  constructor
  · rintro ⟨⟨F₁, F₂, w₁, w₂⟩, h1, h2, h3, h4, h5⟩
    exact ⟨F₁, F₂, h1, h2, w₁, w₂, h3, h4, h5⟩
  · rintro ⟨F₁, F₂, h1, h2, w₁, w₂, h3, h4, h5⟩
    exact ⟨(F₁, F₂, w₁, w₂), h1, h2, h3, h4, h5⟩

theorem arith_lossAtC : ArithOn fun O (p : ℕ × ℕ) => LossAtC O p.1 p.2 := by
  have hsrc : ArithOn fun O (p : ℕ × ℕ) => LossSrcC O p.1 p.2 :=
    (arith_essAt 0).or (arith_essAt 7)
  have hcl : ArithOn fun O (p : ℕ × List ℕ) => ClListC (LossSrcC O p.1) 7 O p.2 :=
    arith_clListC (src := fun O m n => LossSrcC O m n) 7 hsrc
  have h5 : ArithOn fun O (u : (((ℕ × ℕ) × ℕ) × List ℕ) × Asg) =>
      LossTestC O u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.2 :=
    arith_lossTestC.comp
      (f := fun u : (((ℕ × ℕ) × ℕ) × List ℕ) × Asg => (u.1.1.1.1, u.1.1.1.2, u.1.1.2, u.2))
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
  have h4 : ArithOn fun O (u : (((ℕ × ℕ) × ℕ) × List ℕ) × Asg) => LegalRowC 7 O u.1.2 u.2 :=
    (arith_legalRowC 7).comp
      (f := fun u : (((ℕ × ℕ) × ℕ) × List ℕ) × Asg => (u.1.2, u.2))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h3 : ArithOn fun O (r : ((ℕ × ℕ) × ℕ) × List ℕ) => ClListC (LossSrcC O r.1.2) 7 O r.2 :=
    hcl.comp (f := fun r : ((ℕ × ℕ) × ℕ) × List ℕ => (r.1.2, r.2))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h34 : ArithOn fun O (r : ((ℕ × ℕ) × ℕ) × List ℕ) => ClListC (LossSrcC O r.1.2) 7 O r.2 →
      ∀ b, LegalRowC 7 O r.2 b → LossTestC O r.1.1.1 r.1.1.2 r.1.2 b :=
    h3.imp (ArithOn.all (h4.imp h5))
  have h1 : ArithOn fun O (q : (ℕ × ℕ) × ℕ) => (Nat.unpair q.2).2 = q.1.1 :=
    ArithOn.eq (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst)
  have h2 : ArithOn fun O (q : (ℕ × ℕ) × ℕ) => ValidC O q.2 := arith_validC.comp Primrec.snd
  have h12 : ArithOn fun O (q : (ℕ × ℕ) × ℕ) => (Nat.unpair q.2).2 = q.1.1 → ValidC O q.2 →
      ∀ V, ClListC (LossSrcC O q.2) 7 O V → ∀ b, LegalRowC 7 O V b →
        LossTestC O q.1.1 q.1.2 q.2 b :=
    h1.imp (h2.imp (ArithOn.all h34))
  exact ArithOn.all h12

theorem arith_lossC : ArithOn fun O (n : ℕ) => LossC O n := by
  have h' : ∀ {β : Type} [Primcodable β] {k e : β → ℕ}, Primrec k → Primrec e →
      ArithOn fun O x => LossAtC O (k x) (e x) :=
    fun hk he => arith_lossAtC.comp (Primrec.pair hk he)
  have hB : ∀ {β : Type} [Primcodable β] {k : β → ℕ}, Primrec k → Primrec fun x => Bk (k x) :=
    fun hk => primrec_Bk.comp hk
  unfold LossC
  arith [h', hB]

end Arith

/-! ## The hit test for a rational ratio and a rational constant -/

/-- `⌊(qn / qd) ^ j⌋`, the start of bucket `j`. -/
def qbs (qn qd j : ℕ) : ℕ := qn ^ j / qd ^ j

/-- `⌈(qn / qd) ⌊(qn / qd) ^ j⌋⌉ + 3`, the precision of bucket `j`. -/
def qprec (qn qd j : ℕ) : ℕ := (qn * qbs qn qd j + qd - 1) / qd + 3

/-- The numeric data of the hit test for `q = qn / qd` and `C = Cn / Cd`, where
`p = (qn, qd, Cn, Cd)`. -/
def qData (p : ℕ × ℕ × ℕ × ℕ) : HitData where
  bs := qbs p.1 p.2.1
  prec := qprec p.1 p.2.1
  Cn := p.2.2.1
  Cd := p.2.2.2
  Ac := 0
  s0 := 0

theorem ceil_natDiv (a b : ℕ) (hb : 0 < b) : ⌈(a : ℝ) / b⌉₊ = (a + b - 1) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hb']
    have : a ≤ (a + b - 1) / b * b := by
      rw [Nat.mul_comm]
      omega
    exact_mod_cast this
  · have hc := Nat.le_ceil ((a : ℝ) / b)
    rw [div_le_iff₀ hb'] at hc
    have hc' : a ≤ ⌈(a : ℝ) / b⌉₊ * b := by exact_mod_cast hc
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr ?_)
    rw [Nat.succ_mul]
    omega

theorem qbs_eq (qn qd j : ℕ) : qbs qn qd j = bucketStart (((qn : ℚ) / qd : ℚ) : ℝ) j := by
  unfold qbs bucketStart
  rw [← Nat.floor_div_eq_div (K := ℝ), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    div_pow, Nat.cast_pow, Nat.cast_pow]

theorem qprec_eq (qn qd j : ℕ) (hqd : 0 < qd) :
    qprec qn qd j = ⌈(((qn : ℚ) / qd : ℚ) : ℝ) * bucketStart (((qn : ℚ) / qd : ℚ) : ℝ) j⌉₊ + 3 := by
  unfold qprec
  rw [← qbs_eq, ← ceil_natDiv _ _ hqd, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Nat.cast_mul, div_mul_eq_mul_div]

theorem primrec_npow : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec₂ fun a n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ IH => a * IH) n :=
    Primrec.nat_rec (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    show a * _ = _
    rw [ih, pow_succ, Nat.mul_comm]

theorem primrec_qbs : Primrec fun z : ℕ × ℕ × ℕ => qbs z.1 z.2.1 z.2.2 :=
  Primrec.nat_div.comp (primrec_npow.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (primrec_npow.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem primrec_qprec : Primrec fun z : ℕ × ℕ × ℕ => qprec z.1 z.2.1 z.2.2 :=
  Primrec.nat_add.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp Primrec.fst primrec_qbs) (Primrec.fst.comp Primrec.snd))
      (Primrec.const 1)) (Primrec.fst.comp Primrec.snd)) (Primrec.const 3)

/-- The right end of the window of `hitC` for the data `qData`, uniformly. -/
theorem primrec_wRQ : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ =>
    wR (qData z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have hb : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => qbs z.1.1 z.1.2.1 z.2.1 :=
    primrec_qbs.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)))
  have hCn : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hCd : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hn : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hia : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hib : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp hia (Primrec.const 1)) hCd) (primrec_pow2' hb))
      (Primrec.nat_mul.comp (Primrec.nat_add.comp hCn hCd) (primrec_pow2' hn)))
    (Primrec.pair (Primrec.nat_mul.comp (Primrec.nat_mul.comp hib hCd) (primrec_pow2' hb))
      (Primrec.nat_mul.comp hCd (primrec_pow2' (Primrec.nat_add.comp hn hb))))).of_eq
    fun _ => rfl

/-- The left end of the window of `hitC` for the data `qData`, uniformly. -/
theorem primrec_wLQ : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ =>
    wL (qData z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have hb : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => qbs z.1.1 z.1.2.1 z.2.1 :=
    primrec_qbs.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)))
  have hCn : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hCd : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hn : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hia : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hib : Primrec fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ => z.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.pair (Primrec.nat_mul.comp (Primrec.nat_mul.comp hia hCd) (primrec_pow2' hb))
    (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hib hCd)
      (primrec_pow2' hb)) (Primrec.nat_mul.comp (Primrec.nat_add.comp hCn hCd)
        (primrec_pow2' hn)))
      (Primrec.nat_mul.comp hCd (primrec_pow2' (Primrec.nat_add.comp hn hb))))).of_eq
    fun _ => rfl

/-- The precision of `qData`, uniformly. -/
theorem primrec_precQ {α : Type} [Primcodable α] {p : α → ℕ × ℕ × ℕ × ℕ} {j : α → ℕ}
    (hp : Primrec p) (hj : Primrec j) : Primrec fun x => (qData (p x)).prec (j x) :=
  primrec_qprec.comp (Primrec.pair (Primrec.fst.comp hp)
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hp)) hj))

/-- The bucket starts of `qData`, uniformly. -/
theorem primrec_bsQ {α : Type} [Primcodable α] {p : α → ℕ × ℕ × ℕ × ℕ} {j : α → ℕ}
    (hp : Primrec p) (hj : Primrec j) : Primrec fun x => (qData (p x)).bs (j x) :=
  primrec_qbs.comp (Primrec.pair (Primrec.fst.comp hp)
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hp)) hj))

theorem arith_upQ : ArithOn fun O (z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    upC (qData z.1) O z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by
  unfold upC
  refine ArithOn.all (ArithOn.imp (ArithOn.mem 2 (primrec_dcode.comp (Primrec.fst.comp
    Primrec.snd))) (ArithOn.imp (ArithOn.mem 3 (primrec_dcode.comp (Primrec.snd.comp
    Primrec.snd))) (ArithOn.prim (primrecPred_cmpLe.comp ?_))))
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.snd.comp Primrec.snd)
    (Primrec.pair ?_ (Primrec.pair ?_ ?_)))
  · exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.fst))))
  · exact primrec_precQ (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp
      Primrec.fst))
  · exact primrec_wRQ.comp
      (g := fun x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ =>
        (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1)) (by arith)

theorem arith_lowQ : ArithOn fun O (z : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    lowC (qData z.1) O z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by
  unfold lowC
  refine ArithOn.all (ArithOn.imp ((arith_aboveC 2).comp (Primrec.fst.comp Primrec.snd))
    (ArithOn.imp ((arith_aboveC 3).comp (Primrec.snd.comp Primrec.snd))
      (ArithOn.prim (primrecPred_cmpGe.comp ?_))))
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.snd.comp Primrec.snd)
    (Primrec.pair ?_ (Primrec.pair ?_ ?_)))
  · exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.fst))))
  · exact primrec_precQ (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp
      Primrec.fst))
  · exact primrec_wLQ.comp
      (g := fun x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ =>
        (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1)) (by arith)

/-- **The hit test of `CodedTest` is arithmetical uniformly in the ratio and the constant.** -/
theorem arith_hitQ :
    ArithOn fun O (z : (ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) => hitC (qData z.1) O z.2.1 z.2.2 := by
  have h1 : ArithOn fun (_ : Oracle) (x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ) =>
      (qData x.1.1).bs x.1.2.1 ≤ x.2.1 :=
    ArithOn.le (primrec_bsQ (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp
      (Primrec.snd.comp Primrec.fst))) (Primrec.fst.comp Primrec.snd)
  have h2 : ArithOn fun (_ : Oracle) (x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ) =>
      x.2.1 < (qData x.1.1).bs (x.1.2.1 + 1) :=
    ArithOn.lt (Primrec.fst.comp Primrec.snd) (primrec_bsQ (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  have h3 : ArithOn fun O (x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ) =>
      Nat.pair x.2.1 (Nat.pair x.2.2.1 x.2.2.2.1) ∈ O 4 :=
    ArithOn.mem 4 (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have h4 : ArithOn fun O (x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ) =>
      wordC O ((qData x.1.1).prec x.1.2.1) x.1.2.2 x.2.2.2.2 :=
    arith_wordC.comp
      (f := fun x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ =>
        ((qData x.1.1).prec x.1.2.1, x.1.2.2, x.2.2.2.2))
      (Primrec.pair (primrec_precQ (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (by arith))
  have h5 : ArithOn fun O (x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ) =>
      upC (qData x.1.1) O x.1.2.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
    arith_upQ.comp
      (f := fun x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ =>
        (x.1.1, x.1.2.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by arith)
  have h6 : ArithOn fun O (x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ) =>
      lowC (qData x.1.1) O x.1.2.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
    arith_lowQ.comp
      (f := fun x : ((ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) × ℕ × ℕ × ℕ × ℕ =>
        (x.1.1, x.1.2.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by arith)
  refine (ArithOn.ex (P := fun O (z : (ℕ × ℕ × ℕ × ℕ) × ℕ × Asg) (v : ℕ × ℕ × ℕ × ℕ) =>
      (qData z.1).bs z.2.1 ≤ v.1 ∧ v.1 < (qData z.1).bs (z.2.1 + 1) ∧
        Nat.pair v.1 (Nat.pair v.2.1 v.2.2.1) ∈ O 4 ∧
          wordC O ((qData z.1).prec z.2.1) z.2.2 v.2.2.2 ∧
            upC (qData z.1) O z.2.1 v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
              lowC (qData z.1) O z.2.1 v.1 v.2.1 v.2.2.1 v.2.2.2)
    (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))).of_iff fun O z => ?_
  unfold hitC
  constructor
  · rintro ⟨⟨n, ia, ib, w⟩, h1, h2, h3, h4, h5, h6⟩
    exact ⟨n, h1, h2, ia, ib, h3, w, h4, h5, h6⟩
  · rintro ⟨n, h1, h2, ia, ib, h3, w, h4, h5, h6⟩
    exact ⟨(n, ia, ib, w), h1, h2, h3, h4, h5, h6⟩

/-! ## No hit from a bucket on, on codes -/

section NoHit

/-- The moves read by digit `k`: its essential coordinates. -/
noncomputable def digEss {I : Type} (R : Reading I) (k : ℕ) : Finset (Move I) :=
  essOf (R.digit k) (Classical.choose (R.finite k))

theorem digEss_spec {I : Type} (R : Reading I) (k : ℕ) (x y : Path I)
    (h : ∀ ν ∈ digEss R k, x ν = y ν) : R.digit k x = R.digit k y :=
  essOf_eq (Classical.choose_spec (R.finite k)) x y h

theorem mem_digEss {I : Type} (R : Reading I) {k : ℕ} {ν : Move I} :
    ν ∈ digEss R k ↔ Essential (R.digit k) ν :=
  mem_essOf (Classical.choose_spec (R.finite k))

/-- The moves read by the digits below `P`. -/
noncomputable def readMoves {I : Type} [LinearOrder I] (R : Reading I) (P : ℕ) :
    Finset (Move I) :=
  (Finset.range P).biUnion (digEss R)

/-- The moves read by the digits below the precision of bucket `j`, on codes (oracle `1`);
`p = (qn, qd, Cn, Cd)`. -/
def HitSrcC (p : ℕ × ℕ × ℕ × ℕ) (O : Oracle) (j n : ℕ) : Prop :=
  ∃ k, k < qprec p.1 p.2.1 j ∧ EssAt 1 O k n

/-- No legal coded row of the tables with row code `O 0` passes the hit test from bucket `j₁`
on, for `t = (qn, qd, Cn, Cd, j₁)`. -/
def NoHitC (O : Oracle) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∀ j, t.2.2.2.2 ≤ j → ∀ V, ClListC (HitSrcC (t.1, t.2.1, t.2.2.1, t.2.2.2.1) O j) 0 O V →
    ∀ b, LegalRowC 0 O V b → ¬ hitC (qData (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) O j b

variable {I : Type} [LinearOrder I] [WellFoundedLT I] (ι : I ↪ ℕ)

/-- **No hit from bucket `j₁` on, on codes**, for the rational ratio `qn / qd` and the
rational constant `Cn / Cd`. -/
theorem noHitC_iff (T' : Tables I) (R : Reading I) (c : LineCode) (y : ℝ × ℝ)
    {qn qd Cn Cd j₁ : ℕ} (hqd : 0 < qd) (hCd : 0 < Cd) {O : Oracle}
    (hO0 : O 0 = rowCode ι T') (hO1 : O 1 = digitCode ι R)
    (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ c n) :
    NoHitC O (qn, qd, Cn, Cd, j₁) ↔ ∀ x, T'.Legal x → ∀ j ≥ j₁,
      ¬ HitTest R (((qn : ℚ) / qd : ℚ) : ℝ) (((Cn : ℚ) / Cd : ℚ) : ℝ) c y x j := by
  have hbs : ∀ j, (qData (qn, qd, Cn, Cd)).bs j = bucketStart (((qn : ℚ) / qd : ℚ) : ℝ) j :=
    fun j => qbs_eq qn qd j
  have hprec : ∀ j, (qData (qn, qd, Cn, Cd)).prec j =
      ⌈(((qn : ℚ) / qd : ℚ) : ℝ) * bucketStart (((qn : ℚ) / qd : ℚ) : ℝ) j⌉₊ + 3 :=
    fun j => qprec_eq qn qd j hqd
  have hC : ((qData (qn, qd, Cn, Cd)).Cn : ℝ) / (qData (qn, qd, Cn, Cd)).Cd =
      (((Cn : ℚ) / Cd : ℚ) : ℝ) := by
    show (Cn : ℝ) / Cd = _
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have key : ∀ j, (∀ x, T'.Legal x →
      ¬ HitTest R (((qn : ℚ) / qd : ℚ) : ℝ) (((Cn : ℚ) / Cd : ℚ) : ℝ) c y x j) ↔
        ∀ V, ClListC (HitSrcC (qn, qd, Cn, Cd) O j) 0 O V → ∀ b, LegalRowC 0 O V b →
          ¬ hitC (qData (qn, qd, Cn, Cd)) O j b := by
    intro j
    refine rowsC_iff ι T' hO0 (readMoves R (qprec qn qd j)) (src := HitSrcC (qn, qd, Cn, Cd) O j)
      (fun m => ?_)
      (fun x => ¬ HitTest R (((qn : ℚ) / qd : ℚ) : ℝ) (((Cn : ℚ) / Cd : ℚ) : ℝ) c y x j) ?_
      (fun b => ¬ hitC (qData (qn, qd, Cn, Cd)) O j b) ?_
    · unfold HitSrcC readMoves
      simp only [Finset.mem_biUnion, Finset.mem_range, mem_digEss]
      constructor
      · rintro ⟨k, hk, h⟩
        obtain ⟨ν, rfl, hν⟩ := (digDepC_iff ι R hO1 k m).mp h
        exact ⟨ν, ⟨k, hk, hν⟩, rfl⟩
      · rintro ⟨ν, ⟨k, hk, hν⟩, rfl⟩
        exact ⟨k, hk, (digDepC_iff ι R hO1 k _).mpr ⟨ν, rfl, hν⟩⟩
    · refine (hitTest_determined R _ _ c y j _ fun i hi x x' hxx' =>
        digEss_spec R i x x' fun ν hν => hxx' ν ?_).not
      have hi' : i < qprec qn qd j := by rw [← hprec] at hi; exact hi
      unfold readMoves
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi', hν⟩
    · intro b x hb hcov
      exact not_congr (hitC_iff ι R _ _ c y x _ hbs hprec hCd hC hO1 hO2 hO3 hO4 (digEss R)
        (digEss_spec R) hb j fun k hk ν hν => hcov ν (subset_cl T' _ (by
          unfold readMoves
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, hν⟩)))
  constructor
  · intro h x hx j hj
    exact (key j).mpr (h j hj) x hx
  · intro h j hj
    exact (key j).mp fun x hx => h x hx j hj

/-- A nonnegative rational is a quotient of two naturals. -/
theorem rat_eq_natDiv (q : ℚ) (hq : 0 ≤ q) : ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ) = q := by
  have h : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  rw [h]
  exact Rat.num_div_den q

/-- **The hit clause of `GoodThinQ` on codes**: a rational bucket ratio `q > 1` with a cutoff
`j₁` exists iff a code `(qn, qd, j₁)` with `0 < qd < qn` satisfies `NoHitC`. -/
theorem exists_noHitC_iff (T' : Tables I) (R : Reading I) (c : LineCode) (y : ℝ × ℝ)
    {Cn Cd : ℕ} (hCd : 0 < Cd) {O : Oracle} (hO0 : O 0 = rowCode ι T')
    (hO1 : O 1 = digitCode ι R) (hO2 : IsCutCode (O 2) y.1) (hO3 : IsCutCode (O 3) y.2)
    (hO4 : ∀ n ia ib : ℕ, Nat.pair n (Nat.pair ia ib) ∈ O 4 ↔ ((ia : ℤ) - ib) ∈ c n) :
    (∃ q : ℚ, 1 < q ∧ ∃ j₁, ∀ x, T'.Legal x → ∀ j ≥ j₁,
        ¬ HitTest R q (((Cn : ℚ) / Cd : ℚ) : ℝ) c y x j) ↔
      ∃ qn qd j₁ : ℕ, 0 < qd ∧ qd < qn ∧ NoHitC O (qn, qd, Cn, Cd, j₁) := by
  constructor
  · rintro ⟨q, hq, j₁, h⟩
    have he := rat_eq_natDiv q (by linarith)
    have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    refine ⟨q.num.toNat, q.den, j₁, q.den_pos, ?_, ?_⟩
    · have : (q.den : ℚ) < q.num.toNat := by
        rw [← he] at hq
        exact (one_lt_div hd).mp hq
      exact_mod_cast this
    · rw [noHitC_iff ι T' R c y q.den_pos hCd hO0 hO1 hO2 hO3 hO4, he]
      exact h
  · rintro ⟨qn, qd, j₁, hqd, hlt, h⟩
    refine ⟨(qn : ℚ) / qd, ?_, j₁, (noHitC_iff ι T' R c y hqd hCd hO0 hO1 hO2 hO3 hO4).mp h⟩
    exact (one_lt_div (by exact_mod_cast hqd)).mpr (by exact_mod_cast hlt)

end NoHit

theorem arith_hitSrcC :
    ArithOn fun O (z : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) => HitSrcC z.1.1 O z.1.2 z.2 := by
  unfold HitSrcC
  refine ArithOn.ex (ArithOn.and ?_ ?_)
  · exact ArithOn.lt Primrec.snd (primrec_precQ (Primrec.fst.comp (Primrec.fst.comp
      Primrec.fst)) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  · exact (arith_essAt 1).comp (f := fun w : (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ => (w.2, w.1.2))
      (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))

/-- **No hit is arithmetical**, uniformly in `(qn, qd, Cn, Cd, j₁)` and the oracles. -/
theorem arith_noHitC : ArithOn fun O (t : ℕ × ℕ × ℕ × ℕ × ℕ) => NoHitC O t := by
  have hcl : ArithOn fun O (p : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ) =>
      ClListC (HitSrcC p.1.1 O p.1.2) 0 O p.2 :=
    arith_clListC (src := fun O (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) n => HitSrcC p.1 O p.2 n) 0
      arith_hitSrcC
  have hpar : Primrec fun t : ℕ × ℕ × ℕ × ℕ × ℕ => (t.1, t.2.1, t.2.2.1, t.2.2.2.1) := by
    arith
  have h5 : ArithOn fun O (u : (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ) × Asg) =>
      ¬ hitC (qData (u.1.1.1.1, u.1.1.1.2.1, u.1.1.1.2.2.1, u.1.1.1.2.2.2.1)) O u.1.1.2 u.2 :=
    arith_hitQ.not.comp
      (f := fun u : (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ) × Asg =>
        ((u.1.1.1.1, u.1.1.1.2.1, u.1.1.1.2.2.1, u.1.1.1.2.2.2.1), u.1.1.2, u.2))
      (Primrec.pair (hpar.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  have h4 : ArithOn fun O (u : (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ) × Asg) =>
      LegalRowC 0 O u.1.2 u.2 :=
    (arith_legalRowC 0).comp
      (f := fun u : (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ) × Asg => (u.1.2, u.2))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have h3 : ArithOn fun O (r : ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ) =>
      ClListC (HitSrcC (r.1.1.1, r.1.1.2.1, r.1.1.2.2.1, r.1.1.2.2.2.1) O r.1.2) 0 O r.2 :=
    hcl.comp (f := fun r : ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ =>
        (((r.1.1.1, r.1.1.2.1, r.1.1.2.2.1, r.1.1.2.2.2.1), r.1.2), r.2))
      (Primrec.pair (Primrec.pair (hpar.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have h34 : ArithOn fun O (r : ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ) =>
      ClListC (HitSrcC (r.1.1.1, r.1.1.2.1, r.1.1.2.2.1, r.1.1.2.2.2.1) O r.1.2) 0 O r.2 →
        ∀ b, LegalRowC 0 O r.2 b →
          ¬ hitC (qData (r.1.1.1, r.1.1.2.1, r.1.1.2.2.1, r.1.1.2.2.2.1)) O r.1.2 b :=
    h3.imp (ArithOn.all (h4.imp h5))
  have h1 : ArithOn fun (_ : Oracle) (a : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) => a.1.2.2.2.2 ≤ a.2 :=
    ArithOn.le (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.fst)))) Primrec.snd
  have h12 : ArithOn fun O (a : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) => a.1.2.2.2.2 ≤ a.2 →
      ∀ V, ClListC (HitSrcC (a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1) O a.2) 0 O V →
        ∀ b, LegalRowC 0 O V b → ¬ hitC (qData (a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1)) O a.2 b :=
    h1.imp (ArithOn.all h34)
  exact ArithOn.all h12

/-- The coded hit clause of `GoodThinQ` is arithmetical, uniformly in `(Cn, Cd)`. -/
theorem arith_exists_noHitC : ArithOn fun O (p : ℕ × ℕ) =>
    ∃ qn qd j₁ : ℕ, 0 < qd ∧ qd < qn ∧ NoHitC O (qn, qd, p.1, p.2, j₁) := by
  have hb : ArithOn fun O (c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
      0 < c.1.2 ∧ c.1.2 < c.1.1.2 ∧ NoHitC O (c.1.1.2, c.1.2, c.1.1.1.1, c.1.1.1.2, c.2) :=
    (ArithOn.lt (Primrec.const 0) (Primrec.snd.comp Primrec.fst)).and
      ((ArithOn.lt (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst))).and (arith_noHitC.comp
          (f := fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (c.1.1.2, c.1.2, c.1.1.1.1, c.1.1.1.2, c.2))
          (by arith)))
  exact ArithOn.ex (ArithOn.ex (ArithOn.ex hb))

end E1154.CTM
