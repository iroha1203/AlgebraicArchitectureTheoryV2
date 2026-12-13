import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAbsolutePoints
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRelativeReadout

/-! # Forward readout of original absolute endpoint points -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

/-- Given agreement on each fiber, the inverse law for dependent sums recovers the forward matrix
from absolute points in Corollary 8.9. -/
private theorem sigmaCongr_symm_readout {I J V : Type*} {A : I → Type*} {B : J → Type*}
    (e : I ≃ J) (fiber : ∀ i, A i ≃ B (e i))
    (readA : ∀ i, A i → V) (readB : ∀ j, B j → V)
    (read : ∀ i x, readA i x = readB (e i) (fiber i x))
    (y : Sigma B) :
    let x := (Equiv.sigmaCongr e fiber).symm y
    readA x.1 x.2 = readB y.1 y.2 := by
  let x := (Equiv.sigmaCongr e fiber).symm y
  calc
    readA x.1 x.2 = readB (e x.1) (fiber x.1 x.2) := read x.1 x.2
    _ = readB y.1 y.2 := congrArg (fun z : Sigma B => readB z.1 z.2)
      ((Equiv.sigmaCongr e fiber).apply_symm_apply y)

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (n : (P.signature v).SortType → ℕ) (B : NaturalModel R (P.theory v) n)

/-- Use the relation-free vertex of Definition 8.5 to extract the native state map from an absolute
endpoint identification. -/
local instance : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- The absence of partial operations in Definition 8.5 lets the relative matrix formula apply at
each recovered coefficient point. -/
local instance : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Use the category of natural models over the test algebra for the total vertex theory to read the
forward map in Corollary 8.9. -/
local instance : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

/-- The forward matrix extracted from a whole original endpoint isomorphism
is exactly the matrix of its original state map. -/
theorem absolutePointEquiv_symm_forward (y : SemanticEndpointObject (S := S) P v n B) :
    let x := (absolutePointEquiv (S := S) P v n B).symm y
    letI : Algebra (BaseRing (R := R) P) S := x.1.toRingHom.toAlgebra
    pointForward P v n B x.2 = y.2.hom.val.matrices := by
  let readA (f : BaseRing (R := R) P →ₐ[R] S) (p : RelativePoint P v n B f) :
      StateMatrices S id (P.rank v) n :=
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    pointForward P v n B p
  let readB (D : SemanticDiagram P S) (α : SemanticEndpointIso P v n B D) :
      StateMatrices S id (P.rank v) n :=
    α.hom.val.matrices
  have agreement (f : BaseRing (R := R) P →ₐ[R] S) (p : RelativePoint P v n B f) :
      readA f p = readB (semanticPointEquiv (R := R) P f) (relativePointEquiv P v n B f p) := by
    letI : Algebra (BaseRing (R := R) P) S := f.toRingHom.toAlgebra
    exact (pointIso_hom_matrices P v n B p).symm.trans
      (congrArg (fun H : NaturalLinearStateFamily S id (P.rank v) n => H.matrices)
        (relativePointEquiv_hom_val P v n B f p)).symm
  exact sigmaCongr_symm_readout (semanticPointEquiv (R := R) P)
    (relativePointEquiv P v n B) readA readB agreement y

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
