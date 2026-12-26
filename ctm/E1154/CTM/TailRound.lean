import E1154.CTM.IterandLocalize

/-!
# One round of the fusion of §5.3: readings and activation (WP2, for `TailGeneric`)

Paper (`erdos-1154-hausdorff-dimension` v2.1, §5.3 "Fusion and tables", l. 737-790): in round `n`
the fusion activates the newly protected coordinates and reads the first `n + 1` bits of the
named sequence, and the trees at the protected coordinates through height `n + 1`, by finite
ground tables on prefixes of the protected branches.

This file fixes the interface with WP3's `TailTable.lean` (limit, canonical evaluation):

* `ThroughC hξ r t`: the condition `r` cuts its tree at `ξ` into the cone of the node coded by
  `t`. For a filter `G`, "the branch at `ξ` passes through `t`" is `∃ r ∈ G, ThroughC hξ r t`.
* `OnBranch G F f`: the tuple `f : F → node codes` lies on the generic branches.
* `IsTable F tab`: `tab ∈ M` is a finite function on tuples `f : F → node codes`.
* `ReadsBy P c F tab V`: for every `P`-generic `G ∋ c`, some entry of `tab` lies on the
  branches, and every entry on the branches has a value satisfying `V G`.
* `BitsRead τ n F q`: a table on the branches at `F` gives the first `n` bits of `τ` below `q`.
* `TreeRead hξ h F q`: a table on the branches at `F ⊆ ξ` gives the nodes of height `≤ h` of the
  tree at `ξ`, below `restrict q ξ`.
* `Activated hξ L q`: below `restrict q ξ` the tree at `ξ` has one node at each level `≤ L`, and
  norms at least `4` (log width at least `3 B_k / 4`) at all nodes of height `≥ L`.

`BitsRead` is stated over generics of `csIterPoset M (iterSpec M) hβ`; the coordinate notions
(`ThroughC`, `TreeRead`, `Activated`) over generics of `P_ξ`, as `TreeIterKeep` is.

Search record (26 Dec 2026): topology-by-example has no table form for tree iterations (its
`Sacks/Localize.lean` reads names by finite sets only, ported as `FinTree.LocalFinite`);
`IterandFront.exists_reading` (Lemma `one`) is the one-coordinate table.
-/

universe u

namespace E1154.CTM.Iterand

open TopologyByExample.Forcing TopologyByExample.Forcing.FinTree TransitiveModel FilterMiller

section Defs

variable (M : CTM.{u})

/-- The initial segment `P_ξ` of the iteration below a coordinate `ξ < ℵ₂`. -/
noncomputable abbrev PreP {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) : ForcingPoset M.carrier :=
  csIterPoset M (iterSpec M) (ZFSet.mem_insert_of_mem _ hξ)

/-- Two node codes are comparable under `⊑` (`graph IsPre` is `iPar 5`). -/
def Cmp (y t : ZFSet.{u}) : Prop :=
  ZFSet.pair y t ∈ (graph IsPre : ZFSet.{u}) ∨ ZFSet.pair t y ∈ (graph IsPre : ZFSet.{u})

/-- `r` cuts its tree at `ξ` into the cone of the node coded by `t`: every `P_ξ`-generic through
`restrict r ξ` evaluates `r(ξ)` to a tree all of whose nodes are comparable with `t`. -/
def ThroughC {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (r t : ZFSet.{u}) : Prop :=
  ξ ∈ dom r ∧ ∀ G, IsGeneric (PreP M hξ) G → restrict r ξ ∈ G →
    ∀ y ∈ val G (apply r ξ), Cmp y t

/-- The tuple `f` (a function on `F`) lies on the branches of the filter `G`. -/
def OnBranch (G : Set ZFSet.{u}) (F f : ZFSet.{u}) : Prop :=
  ∀ ξ ∈ F, ∃ hξ : ξ ∈ aleph2In M.carrier, ∃ r ∈ G, ThroughC M hξ r (apply f ξ)

/-- A finite ground table indexed by tuples of node codes on `F`. Heights may differ. -/
def IsTable (F tab : ZFSet.{u}) : Prop :=
  tab ∈ M.carrier ∧ IsFunction tab ∧ (dom tab).toSet.Finite ∧
    ∀ f ∈ dom tab, ZFSet.IsFunc F (st pNorm.Full : ZFSet.{u}) f

/-- `tab` reads `V` along the branches at `F`, for the generics of `P` through `c`: some entry
lies on the branches, and every entry on the branches gives a correct value. -/
def ReadsBy (P : ForcingPoset M.carrier) (c F tab : ZFSet.{u})
    (V : Set ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  IsTable M F tab ∧ ∀ G, IsGeneric P G → c ∈ G →
    (∃ f ∈ dom tab, OnBranch M G F f) ∧ ∀ f ∈ dom tab, OnBranch M G F f → V G (apply tab f)

/-- A node code of height at most `h` (`st Full` is `iPar 4`, `graph LongGe` is `iPar 7`). -/
def HeightLe (h y : ZFSet.{u}) : Prop :=
  y ∈ (st pNorm.Full : ZFSet.{u}) ∧ ZFSet.pair (insert h h) y ∉ (graph LongGe : ZFSet.{u})

variable {β : ZFSet.{u}} (hβ : β ∈ insert (aleph2In M.carrier) (aleph2In M.carrier))

/-- The first `n` bits of `τ` are read below `q` by a ground table on the branches at `F`. -/
def BitsRead (τ n F q : ZFSet.{u}) : Prop :=
  ∃ tab, ReadsBy M (csIterPoset M (iterSpec M) hβ) q F tab
    (fun G w ↦ ∀ k ∈ n, ZFSet.pair k (apply w k) ∈ val G τ)

/-- The nodes of height `≤ h` of the tree at `ξ` are read below `restrict q ξ` by a ground table
on the branches at `F ⊆ ξ`. -/
def TreeRead {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (h F q : ZFSet.{u}) : Prop :=
  F ⊆ ξ ∧ ∃ tab, ReadsBy M (PreP M hξ) (restrict q ξ) F tab
    (fun G x ↦ ∀ y, HeightLe h y → (y ∈ val G (apply q ξ) ↔ y ∈ x))

/-- One node at each level `≤ L`, and norms at least `4` from height `L` on, for a code `x`.
(`∀ j ∈ ω, L ∈ j → (j, y) ∉ graph LongGe` says that `y` has height at most `L`.) -/
def StemNormOn (x L : ZFSet.{u}) : Prop :=
  (∀ y ∈ x, ∀ y' ∈ x, (∀ j ∈ ZFSet.omega.{u}, L ∈ j → ZFSet.pair j y ∉ (graph LongGe : ZFSet.{u})) →
      (∀ j ∈ ZFSet.omega.{u}, L ∈ j → ZFSet.pair j y' ∉ (graph LongGe : ZFSet.{u})) →
      (∀ j ∈ ZFSet.omega.{u}, ZFSet.pair j y ∈ (graph LongGe : ZFSet.{u}) ↔
        ZFSet.pair j y' ∈ (graph LongGe : ZFSet.{u})) → y = y') ∧
    NormGeOn ZFSet.omega (graph LongGe) (graph IsFst) (graph NorGe) (graph IsKid) x (en (4 : ℕ)) L

/-- The coordinate `ξ` of `q` is activated at height `L`. -/
def Activated {ξ : ZFSet.{u}} (hξ : ξ ∈ aleph2In M.carrier) (L q : ZFSet.{u}) : Prop :=
  L ∈ ZFSet.omega.{u} ∧ ξ ∈ dom q ∧
    ∀ G, IsGeneric (PreP M hξ) G → restrict q ξ ∈ G → StemNormOn (val G (apply q ξ)) L

end Defs

/-! ### Meaning on codes of trees -/

theorem stemNormOn_st (T : Set (List ℕ)) (L : ℕ) :
    StemNormOn (st T : ZFSet.{u}) (en L) ↔
      (∀ s ∈ T, ∀ t ∈ T, s.length ≤ L → t.length ≤ L → s.length = t.length → s = t) ∧
        pNorm.NormGe T 4 L := by
  unfold StemNormOn
  rw [normGeOn_st]
  refine and_congr_left fun _ ↦ ?_
  rw [ball_st_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [ball_st_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hle (r : List ℕ) : (∀ j ∈ (ZFSet.omega : ZFSet.{u}), (en L : ZFSet.{u}) ∈ j →
      ZFSet.pair j (en r : ZFSet.{u}) ∉ (graph LongGe : ZFSet.{u})) ↔ r.length ≤ L := by
    rw [forall_omega (α := ℕ)]
    simp only [mem_graph, LongGe]
    refine ⟨fun h ↦ ?_, fun h j hj hl ↦ ?_⟩
    · by_contra hlt
      exact h (L + 1) ((zfNat_mem_zfNat_iff L (L + 1)).mpr (Nat.lt_succ_self L))
        (show L + 1 ≤ r.length by omega)
    · have hLj : L < j := (zfNat_mem_zfNat_iff L j).mp hj
      have hjr : j ≤ r.length := hl
      omega
  rw [hle s, hle t]
  simp only [mem_graph, LongGe, forall_omega (α := ℕ)]
  constructor
  · intro h hs ht hst
    exact en_injective (h hs ht fun j ↦ by rw [hst])
  · intro h hs ht hj
    have hst : s.length = t.length := by
      apply le_antisymm
      · exact (hj s.length).mp le_rfl
      · exact (hj t.length).mpr le_rfl
    rw [h hs ht hst]

end E1154.CTM.Iterand
