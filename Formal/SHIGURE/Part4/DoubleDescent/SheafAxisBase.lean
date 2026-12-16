import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisTests
import Formal.SHIGURE.Part2.Recovery.DeclarationRestriction

/-! # Changing coefficients of declaration transitions in Definition 10.4

## Implementation notes

Restrict the original models on both the charts and their intersections.
The two exchange isomorphisms compare the endpoints before and after
restriction. Working only with the primitive fields would also introduce
markings chosen by the inverse equivalence at the new base.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U) (f : T ⟶ S)

/-- Pull the whole structure on each declaration piece back along the coefficient map. -/
def baseCharts : (presentation S P).Charts K ⥤ (presentation T P).Charts K :=
  Functor.pi fun i => restrictStructureFunctor (signature (K.piece i)) f

/-- Restrict over each actual intersection, including the diagonal of the cover. -/
def basePairs : (presentation S P).Overlaps K ⥤ (presentation T P).Overlaps K :=
  Functor.pi fun z =>
    restrictStructureFunctor (signature (WholeContext.Presentation.intersection K z)) f

/-- Coefficient restriction of the raw declaration data with both comparisons of (10.1). -/
def baseChange : Transition.Change
    ((presentation S P).source K) ((presentation S P).target K)
    ((presentation T P).source K) ((presentation T P).target K)
    (baseCharts K f) (basePairs K f) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft (Pi.eval (fun i => Whole S (K.piece i)) z.2)
      (restrictDeclarations_changeIso f
        (inclusion ((Inclusion.Native.meets P).right (K.piece z.1) (K.piece z.2)))).symm,
    NatIso.pi' fun z => Functor.isoWhiskerLeft (Pi.eval (fun i => Whole S (K.piece i)) z.1)
      (restrictDeclarations_changeIso f
        (inclusion ((Inclusion.Native.meets P).left (K.piece z.1) (K.piece z.2)))).symm⟩

/-- Both comparisons in the sheaf realization act by identity maps on the overlap. -/
theorem baseChange_transition (A : (presentation S P).Raw K) :
    ((baseChange K f).move A).iso.hom = (basePairs K f).map A.iso.hom := by
  change 𝟙 _ ≫ (basePairs K f).map A.iso.hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- At a common sort the transported transition is the restriction of the given sheaf map. -/
theorem edge_baseChange (A : (presentation S P).Raw K) (i j : K.Index)
    (s : P.signature.SortType) (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    edge K ((baseChange K f).move A) i j s hi hj =
      (Scheme.zariskiTopology.overMapPullback (Type u) f).map (edge K A i j s hi hj) :=
  congrArg (fun m => (m (i,j)).onSort ⟨s,hi,hj⟩) (baseChange_transition K f A)

/-- The same restriction acts on all structure maps of Definition 10.4. -/
theorem baseChange_map_onSort {A B : (presentation S P).Raw K} (m : A ⟶ B)
    (i : K.Index) (s : SortName (K.piece i)) :
    (((baseChange K f).apply.map m).app i).onSort s =
      (Scheme.zariskiTopology.overMapPullback (Type u) f).map ((m.app i).onSort s) := rfl

end SHIGURE.SheafSupport
