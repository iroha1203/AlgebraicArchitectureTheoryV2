import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedPrimitives

/-! # Recover preservation by the inverse of each reference identification -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open MvPolynomial
open SHIGURE.SemanticChanges
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Read the inverse frame as a natural linear operation on the named carrier, using the recorded
rank agreement. -/
def FrameAt.inverseNatural {s : Fin D.carrierCount} (a : FrameAt D s) (A : SemanticData D R) :
    NaturalLinearMap R (D.rank s) (D.rank s) :=
  retypeLinear (congrArg D.rank a.property.symm) (congrArg D.rank a.property.symm) (A.frameInverse a.val)

/-- Admissibility of the raw record gives both inverse identities for the frame and its inverse on
every test algebra. -/
theorem FrameAt.inverse_pair {s : Fin D.carrierCount} (a : FrameAt D s)
    (c : k →+* R) (A : SemanticObject (rawPresentation D k) c)
    (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank s) → T) :
    (a.natural A.val).run ((a.inverseNatural A.val).run x) = x ∧
      (a.inverseNatural A.val).run ((a.natural A.val).run x) = x := by
  obtain ⟨a,rfl⟩ := a
  exact A.property.2.2.1 T a x

/-- Invert the forward homomorphism square by substituting inverse-framed
arguments and applying the inverse output frame. This proves preservation by
the inverse map for every primitive and every test algebra. -/
theorem FramedPrimitive.inverse_square {p : Fin D.primitiveCount} (f : FramedPrimitive D k p)
    (c : k →+* R) (A : SemanticObject (rawPresentation D k) c) (h : f.Holds c A.val)
    (T : Type u) [CommRing T] [Algebra R T] (y : D.InputCoordinate p → T) :
    (f.output.inverseNatural A.val).run (fun j => aeval y (MvPolynomial.map c (f.reference j))) =
      fun j => (A.val.primitive p j).run (fun i : D.InputCoordinate p =>
        ((f.input i.1).inverseNatural A.val).run (fun z => y ⟨i.1,z⟩) i.2) := by
  let x (i : D.InputCoordinate p) :=
    ((f.input i.1).inverseNatural A.val).run (fun z => y ⟨i.1,z⟩) i.2
  have back (i : D.InputCoordinate p) :
      ((f.input i.1).natural A.val).run (fun z => x ⟨i.1,z⟩) i.2 = y i :=
    congrFun ((f.input i.1).inverse_pair c A T (fun z => y ⟨i.1,z⟩)).1 i.2
  have forward := h T x
  rw [funext back] at forward
  rw [← forward]
  exact (f.output.inverse_pair c A T _).2

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
