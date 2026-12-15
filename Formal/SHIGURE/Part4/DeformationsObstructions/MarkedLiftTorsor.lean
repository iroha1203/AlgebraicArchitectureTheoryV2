import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftTransport

/-!
# The derivation torsor of marked diagram lifts (Theorem 12.2)

The action is the one induced by addition in the square-zero extension.
Reading any chart function, including an inverse entry, recovers that
specific addition formula.
-/

noncomputable section
namespace SHIGURE.MarkedLift
open CategoryTheory SemanticChanges.CompletionCandidates
open ConstrainedChanges ConstrainedChanges.FinitePolynomialCandidateBaseChange

universe u
variable {k R B : Type u} [CommRing k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B] (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R)
  (π : B →ₐ[k] R)
  (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥)
  (hne : Nonempty (Solutions P D π))

/-- The correspondence from extension lifts to the actual marked solutions. -/
def fromExtension :
    letI := (point P D).toAlgebra
    SquareZero.Lift P.chart.CoordinateRing (Algebra.Extension.ofSurjective π hp) ≃
      Solutions P D π :=
  (extensionPoints P D π hp).symm.trans (lifts P D π)

/-- The derivation torsor on independent marked diagrams. -/
def solutionTorsor :
    letI := (point P D).toAlgebra
    AddTorsor (_root_.Derivation k P.chart.CoordinateRing (Algebra.Extension.ofSurjective π hp).Cotangent)
      (Solutions P D π) := by
  letI := (point P D).toAlgebra
  let e := fromExtension P D π hp
  exact transport (SquareZero.liftTorsor (E := Algebra.Extension.ofSurjective π hp) h (hne.map e.symm)) e

/-- Theorem 12.2 computes the translated value of every marked chart function. -/
theorem solutionTorsor_apply :
    letI := (point P D).toAlgebra
    ∀ (d : _root_.Derivation k P.chart.CoordinateRing (Algebra.Extension.ofSurjective π hp).Cotangent)
      (E : Solutions P D π) (a : P.chart.CoordinateRing),
    ((lifts P D π).symm ((solutionTorsor P D π hp h hne).vadd d E)).val a =
      ((lifts P D π).symm E).val a +
        (show B from SquareZero.includeCoeff (E := Algebra.Extension.ofSurjective π hp) h (d a)) := by
  letI := (point P D).toAlgebra
  intro d E a
  let e := fromExtension P D π hp
  have w := transport_vadd
    (SquareZero.liftTorsor (E := Algebra.Extension.ofSurjective π hp) h (hne.map e.symm)) e d E
  exact congrArg (fun f => f.val a) w

/-- The class of a difference has the specified order, target minus source. -/
theorem solutionTorsor_sub (E F : Solutions P D π) (a : P.chart.CoordinateRing) :
    letI := (point P D).toAlgebra
    SquareZero.includeCoeff (E := Algebra.Extension.ofSurjective π hp) h
        (((solutionTorsor P D π hp h hne).vsub E F) a) =
      ((lifts P D π).symm E).val a - ((lifts P D π).symm F).val a := by
  letI := (point P D).toAlgebra
  let e := fromExtension P D π hp
  exact SquareZero.includeCoeff_difference (E := Algebra.Extension.ofSurjective π hp) h
    (e.symm E) (e.symm F) a

end SHIGURE.MarkedLift
