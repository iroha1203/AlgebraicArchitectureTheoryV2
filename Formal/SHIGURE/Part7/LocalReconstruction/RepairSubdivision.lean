import Formal.SHIGURE.Part7.LocalReconstruction.RepairRuleComparison
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairIso
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitMoves
import Formal.SHIGURE.Part4.Ariadne.NetworkSplitOperations

/-! # Retaining the pair groupoid under subdivision in Example 22.6

## Implementation notes

With the strict fixed identification, physical realization bijects
both objects and each hom set. Its isomorphism of categories composes
directly with the split of Theorem 11.12. The second factor is the
codiscrete groupoid on the new kernel. The old comparison and both
middle labels recover the action on the inserted vertex. On the actual
repeated reflection of Example 11.14 the old vertex is fixed, and all
three choices of the first correction are linked by these translations.
-/

noncomputable section

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory Quiver SHIGURE.Ariadne Subdivision Table

namespace SplitExample

open Network AffineTower

/-- Recover the graph of both segments of the repeated reflection. -/
abbrev ExpandedTable (x y : F) (S : Set design.Candidate) :=
  Strict ((division x y).frame (diagram true x y)) (layout repeated design)
    (scope repeated design eligible S)

/-- Coordinate chart using the old repair and the full additional field element. -/
def chart (x y : F) (S : Set design.Candidate) :
    ExpandedTable x y S ≃ Repairs true x y S × F :=
  (strictObjects _ _ _).trans (contract x y S)

/-- Distinct graph tables over the same old zero repair are linked by a comparison.
Keeping just the old repair would merge these two inputs to reconstruction. -/
theorem separate :
    ∃ A B : ExpandedTable 0 0 ∅, A ≠ B ∧ Nonempty (A ⟶ B) := by
  let q := (answers true 0 0 ∅).symm ⟨(0, 0, 0, 0), zero_test.1⟩
  let c := chart 0 0 ∅
  refine ⟨c.symm (q, 0), c.symm (q, 1), ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrArg Prod.snd (c.symm.injective h))
  · apply (physicalHoms _ _ _ (c.symm (q, 0)) (c.symm (q, 1))).nonempty_congr.mpr
    apply (contractHom 0 0 ∅ _ _).nonempty_congr.mpr
    apply (nonempty_hom_iff_eq true 0 0 ∅ _ _).mpr
    exact (congrArg Prod.fst (c.apply_symm_apply (q, 0))).trans
      (congrArg Prod.fst (c.apply_symm_apply (q, 1))).symm

end SplitExample

namespace Table

universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {e : Edge V}

/-- For the strict chart, physical realization has an explicit inverse on every hom. -/
def strictFullyFaithful (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    (toPhysical H L S (fun _ : Unit => Unit)).FullyFaithful where
  preimage {A B} := (physicalHoms H L S A B).symm
  map_preimage {A B} := (physicalHoms H L S A B).apply_symm_apply
  preimage_map {A B} := (physicalHoms H L S A B).symm_apply_apply

/-- The strict chart and actual repairs are isomorphic in `Cat`. -/
def strictIso (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Cat.of (Repair H L S) ≅ Cat.of (Strict H L S) :=
  ReadingFunctor.iso (strictFullyFaithful H L S) (strictObjects H L S).symm
    (strictObjects H L S).apply_symm_apply (strictObjects H L S).symm_apply_apply

variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)
  (H : Frame K R)

/-- The local tables of the subdivided network recover the actual product, with
one new object for each possible middle parameter. -/
def pairIso :
    Cat.of (Strict (F.frame H) (layout e L) (scope e L h S)) ≅
      Cat.of (Repair H L S × Codiscrete F.Mid) :=
  (strictIso (F.frame H) (layout e L) (scope e L h S)).symm ≪≫ F.pairIso L h S H

/-- The contracted object and the chosen first correction of each full table. -/
def pairObjects :
    Strict (F.frame H) (layout e L) (scope e L h S) ≃ Repair H L S × Codiscrete F.Mid :=
  (strictObjects _ _ _).trans (F.repairPair L h S H)

/-- Every old comparison lifts uniquely between any two specified local table endpoints. -/
def pairHoms (A B : Strict (F.frame H) (layout e L) (scope e L h S)) :
    (A ⟶ B) ≃ ((pairObjects F L h S H A).1 ⟶ (pairObjects F L h S H B).1) :=
  (physicalHoms _ _ _ A B).trans (F.oldHom L h S H _ _)

variable {F L h S H}

/-- Every primitive value on an old vertex is read from the same graph as before. -/
theorem pairHoms_app {A B : Strict (F.frame H) (layout e L) (scope e L h S)}
    (f : A ⟶ B) (x : V) :
    (pairHoms F L h S H A B f).app x = R.vertical (f.graph.apply (Node.old x) 0) := rfl

/-- The middle component is determined by both first corrections and the old comparison
at the source. Deleting that graph would lose this value. -/
theorem pairHoms_middle {A B : Strict (F.frame H) (layout e L) (scope e L h S)}
    (f : A ⟶ B) :
    f.graph.apply Node.mid 0 = (pairObjects F L h S H B).2.as -
      (pairObjects F L h S H A).2.as + F.rhoLeft (f.graph.apply (Node.old e.1) 0) :=
  F.middle_label L h S H (physicalHoms _ _ _ A B f)

/-- Changing the name of the middle coordinate preserves the product on objects and homs.
The affine case uses the label equivalence from the actual kernel to its vector space. -/
def pairCoordinates (C : Type*) [Category C] {U U' : Type t} (e : U ≃ U') :
    Cat.of (C × Codiscrete U) ≅ Cat.of (C × Codiscrete U') := by
  let G := (𝟭 C).prod (Codiscrete.functorOfFun e)
  let p : G.FullyFaithful := {
    preimage f := (f.1, ⟨⟩)
    map_preimage _ := CategoryTheory.Prod.hom_ext rfl (@Subsingleton.elim Unit _ _ _)
    preimage_map _ := CategoryTheory.Prod.hom_ext rfl (@Subsingleton.elim Unit _ _ _)
  }
  let E : (C × Codiscrete U) ≃ (C × Codiscrete U') :=
    (Equiv.refl _).prodCongr ((codiscreteEquiv.trans e).trans codiscreteEquiv.symm)
  exact (ReadingFunctor.iso p E.symm E.apply_symm_apply E.symm_apply_apply).symm

end Table

namespace SplitExample

open Network AffineTower

variable (x y : F) (S : Set design.Candidate)
local notation "O" => ops true x y
local notation "m" => midLabel (O) (O) repeated firstOp secondOp (factors x y)

/-- For the actual finite affine network the additional groupoid is explicitly the
pair groupoid on the three-element field. -/
def fieldPairIso :
    Cat.of (ExpandedTable x y S) ≅ Cat.of (Repairs true x y S × Codiscrete F) :=
  Table.pairIso (division x y) design eligible S (diagram true x y) ≪≫
    Table.pairCoordinates (Repairs true x y S) (m).toEquiv

/-- The isomorphism keeps the old physical repair and the actual first correction. -/
theorem fieldPairIso_obj (A : ExpandedTable x y S) :
    (fieldPairIso x y S).hom.toFunctor.obj A =
      ((chart x y S A).1, Codiscrete.mk (chart x y S A).2) := rfl

/-- Contracting an arbitrary pair of expanded graphs retains every comparison. -/
def restrictHom (A B : ExpandedTable x y S) :
    (A ⟶ B) ≃ ((chart x y S A).1 ⟶ (chart x y S B).1) :=
  (physicalHoms _ _ _ A B).trans (contractHom x y S _ _)

/-- Exactly one comparison exists for every ordered pair over an old repair. -/
theorem hom_exists (A B : ExpandedTable x y S) :
    Nonempty (A ⟶ B) ↔ (chart x y S A).1 = (chart x y S B).1 :=
  (restrictHom x y S A B).nonempty_congr.trans (nonempty_hom_iff_eq true x y S _ _)

/-- The inserted translation acts on both corrections by its entire parameter. -/
theorem both_labels {A B : ExpandedTable x y S} (f : A ⟶ B) :
    let a : Expanded x y S := strictObjects _ _ _ A
    let b : Expanded x y S := strictObjects _ _ _ B
    let r := (m) (f.graph.apply Node.mid 0)
    alpha x y S b = alpha x y S a + r ∧ beta x y S b = beta x y S a + r :=
  diagonal x y S (physicalHoms _ _ _ A B f)

/-- This translation is the difference of the two first corrections. -/
theorem middle_value {A B : ExpandedTable x y S} (f : A ⟶ B) :
    (m) (f.graph.apply Node.mid 0) = (chart x y S B).2 - (chart x y S A).2 :=
  (sub_eq_iff_eq_add'.mpr (both_labels x y S f).1).symm

/-- All three labels above each old repair are kept. Every pair has exactly its specified
middle translation, including the identity when the labels agree. -/
theorem all_middle (a : Repairs true x y S) (r s : F) :
    let A := (chart x y S).symm (a, r)
    let B := (chart x y S).symm (a, s)
    (A = B ↔ r = s) ∧ ∃! f : A ⟶ B, (m) (f.graph.apply Node.mid 0) = s - r := by
  intro A B
  have ha : chart x y S A = (a, r) := (chart x y S).apply_symm_apply _
  have hb : chart x y S B = (a, s) := (chart x y S).apply_symm_apply _
  constructor
  · rw [← (chart x y S).injective.eq_iff, ha, hb, Prod.mk.injEq, and_iff_right rfl]
  · obtain ⟨f⟩ := (hom_exists x y S A B).mpr (by rw [ha, hb])
    refine ⟨f, ?_, fun g _ => (restrictHom x y S A B).injective
      ((hom_subsingleton true x y S _ _).allEq _ _)⟩
    exact (middle_value x y S f).trans (by rw [ha, hb])

/-- Every recovered segment has its own original affine graph on every argument, even
when their composite on the old network is unchanged. -/
theorem segments (A : ExpandedTable x y S) (t : F) :
    let a : Expanded x y S := strictObjects _ _ _ A
    (show F ≃ᵃ[F] F from a.op (first repeated)) t = t + 1 + (chart x y S A).2 ∧
    (show F ≃ᵃ[F] F from a.op (second repeated)) t = -t + 1 + beta x y S a ∧
    (show F ≃ᵃ[F] F from a.op (second repeated))
      ((show F ≃ᵃ[F] F from a.op (first repeated)) t) =
      -t + (answers true x y S (chart x y S A).1).val.2.1 := by
  intro a
  obtain ⟨h₁, h₂⟩ := pair_operations x y S a t
  refine ⟨h₁, h₂, ?_⟩
  change _ = -t + (answers true x y S (contract x y S a).1).val.2.1
  rw [evaluate_pair, contraction, add_sub_assoc]

end SplitExample

end SHIGURE.Reconstruction.RepairRule
