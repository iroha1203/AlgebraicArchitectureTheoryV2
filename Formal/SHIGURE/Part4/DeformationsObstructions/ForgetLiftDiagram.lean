import Formal.SHIGURE.Part4.DeformationsObstructions.ForgetLiftFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftFiber

/-!
# Forgetting the bases of a lifted semantic diagram (Setting 12.1)

Implementation notes. The coefficient functor of Definition 8.5 acts on
whole diagrams, so a vertex comparison is shared by all incident edges.
Taking a product of separate edge fibers would lose that constraint.
Only the source is discrete, since a point of the marked chart specifies
all coordinates. The construction works for any coefficient map, including
the square-zero reductions of Setting 12.1.
-/

noncomputable section
namespace SHIGURE.Unmarked
open CategoryTheory SemanticChanges.CompletionCandidates ConstrainedChanges

universe u
variable {k R B : Type u} [CommRing k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)
  (π : B →ₐ[k] R)

/-- The groupoid of lifts of the entire diagram with specified reduction to `D`. -/
abbrev DiagramLifts := Lifts (semanticDiagramCoefficientFunctor (P := P) π) D

/-- Evaluate a lifted point by Theorem 12.2 before forgetting its bases.
The literal reduction supplies the identification in the groupoid fiber. -/
def forgetPoints : Discrete (MarkedLift.Points P D π) ⥤ DiagramLifts P D π :=
  Discrete.functor (fun g : MarkedLift.Points P D π => Discrete.mk (MarkedLift.lifts P D π g)) ⋙
    Unmarked.forget (semanticDiagramCoefficientFunctor (P := P) π) D

/-- The projection of `forgetPoints` recovers the diagram of Theorem 8.6
with every operation, edge and fixed identification evaluated at the lift. -/
theorem forgetPoints_obj_fst (g : MarkedLift.Points P D π) :
    ((forgetPoints P D π).obj (Discrete.mk g)).fst = P.ringPointSemanticEquiv g.val := rfl

/-- The chosen reduction in `forgetPoints` comes from naturality of the chart
and the equation defining the point fiber of Setting 12.1. -/
theorem forgetPoints_obj_iso (g : MarkedLift.Points P D π) :
    ((forgetPoints P D π).obj (Discrete.mk g)).iso =
      eqToIso ((MarkedLift.reduction_iff P D π g.val).mpr g.property) := rfl

/-- For arbitrary lifts, each whole-diagram comparison preserving the two
chosen reductions gives a unique arrow of the groupoid of Setting 12.1. -/
def diagramArrows (x y : DiagramLifts P D π) :
    (x ⟶ y) ≃ {f : WholeDiagramComparison x.fst y.fst //
      (semanticDiagramCoefficientFunctor (P := P) π).map f ≫ y.iso.hom = x.iso.hom} :=
  arrows (semanticDiagramCoefficientFunctor (P := P) π) D x y

end SHIGURE.Unmarked
