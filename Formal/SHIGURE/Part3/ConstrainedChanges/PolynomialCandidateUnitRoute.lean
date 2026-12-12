import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIdentifiedVertexBase
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIdentifiedColumn

/-! # The unit on an identified execution

## Implementation notes

Use a common quotient vertex for all tests before instantiating
the underlying execution by an independent marked diagram.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {D : Type*} [Category D] {X : Scheme.{u}}
    (F G : D ⥤ TotalCategory (sheafPolynomialDiagramSemantics X))
    (e : F ⋙ nativePolynomialPullback (𝟙 X) ≅ G)

/-- Compare an identified execution with the original in
Theorem 8.6 via the given total unit. -/
def unitRoute : G ≅ F :=
  e.symm ≪≫ Functor.isoWhiskerLeft F (nativePolynomialPullbackUnit X)

/-- The identified unit of Theorem 8.6 is over the original
vertex theory when the identification is equality transport. -/
theorem unitRoute_base (v : D) (h : ∃ p, e.app v = eqToIso p) :
    ∃ p, ((unitRoute F G e).hom.app v).base = eqToHom p :=
  identifiedUnit_base (A := F.obj v) (e.app v) h

/-- Every mark of Definition 8.5 which follows the identified
coefficient action returns to itself along the unit. -/
theorem unitRoute_pin (v : D) (n : ℕ)
    (p : Points (Marked.freeModuleSheaf X n) (F.obj v))
    (t : Points (Marked.freeModuleSheaf X n) (G.obj v))
    (h : map (Marked.freeModuleSheaf X n) (e.hom.app v) (pullbackPoint (𝟙 X) n p) = t) :
    map (Marked.freeModuleSheaf X n) ((unitRoute F G e).hom.app v) t = p :=
  identifiedPoint_unit (A := F.obj v) (e.app v) p t h

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
