import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateChartNaturality
import Formal.SHIGURE.Part4.HomologicalFoundations.SquarePoint

/-!
# Marked lifts in a finite diagram chart (Setting 12.1 and Theorem 12.2)

Implementation notes. The semantic fiber uses literal equality after
reduction because the chart has fixed bases and identifications. Passing
to isomorphism classes would lose the specified identification. The
coordinate algebra includes the inverse variables of Definition 8.5.
-/

noncomputable section
namespace SHIGURE.MarkedLift
open CategoryTheory SemanticChanges.CompletionCandidates
open ConstrainedChanges ConstrainedChanges.FinitePolynomialCandidateBaseChange

universe u
variable {k R B : Type u} [CommRing k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)
  (π : B →ₐ[k] R)

/-- The point representing the original diagram, including the fixed data. -/
def point : P.chart.CoordinateRing →ₐ[k] R :=
  P.ringPointSemanticEquiv.symm D

/-- Lifts of the diagram with the specified reduction, before forgetting the bases. -/
abbrev Solutions :=
  {E : SemanticDiagram P B // (semanticDiagramCoefficientFunctor (P := P) π).obj E = D}

/-- The scheme-point fiber of the chart of Theorem 8.6. -/
abbrev Points :=
  {g : P.chart.CoordinateRing →ₐ[k] B // π.comp g = point P D}

/-- The chosen point recovers the actual semantic diagram. -/
theorem recover : P.ringPointSemanticEquiv (point P D) = D :=
  P.ringPointSemanticEquiv.apply_symm_apply D

/-- The two reduction conditions agree for every lift candidate. -/
theorem reduction_iff (g : P.chart.CoordinateRing →ₐ[k] B) :
    (semanticDiagramCoefficientFunctor (P := P) π).obj (P.ringPointSemanticEquiv g) = D ↔
      π.comp g = point P D := by
  rw [ringPointSemanticEquiv_natural]
  exact P.ringPointSemanticEquiv.apply_eq_iff_eq_symm_apply

/-- Theorem 12.2 compares all marked lifts with all scheme-point lifts. -/
def lifts : Points P D π ≃ Solutions P D π where
  toFun g := ⟨P.ringPointSemanticEquiv g.val, (reduction_iff P D π _).mpr g.property⟩
  invFun E := ⟨P.ringPointSemanticEquiv.symm E.val, (reduction_iff P D π _).mp (by
    rw [Equiv.apply_symm_apply]
    exact E.property)⟩
  left_inv g := Subtype.ext (P.ringPointSemanticEquiv.symm_apply_apply g.val)
  right_inv E := Subtype.ext (P.ringPointSemanticEquiv.apply_symm_apply E.val)

/-- Relate the scheme-point fiber to the extension used by the derivation torsor. -/
def extensionPoints (hp : Function.Surjective π) :
    letI := (point P D).toAlgebra
    Points P D π ≃ SquareZero.Lift P.chart.CoordinateRing (Algebra.Extension.ofSurjective π hp) := by
  letI := (point P D).toAlgebra
  exact
    { toFun := fun g => ⟨g.val, fun a => DFunLike.congr_fun g.property a⟩
      invFun := fun g => ⟨g.val, AlgHom.ext g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end SHIGURE.MarkedLift
