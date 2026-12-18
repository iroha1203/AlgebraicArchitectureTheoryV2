import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolCoordinate
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.AffineAlgebraPoints

/-! # Relative affine representation of Example 13.6 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory
variable {R : Type u} [CommRing R] (a : ℕ → R) (S : Type u) [CommRing S] [Algebra R S]

/-- The relative affine scheme defined by all preservation equations. -/
def scheme := specOver (k := R) (Coordinate a)

/-- Over each commutative test algebra the scheme represents the solution set. -/
def pointsEquiv :
    (specOver (k := R) S ⟶ scheme a) ≃ Points (algebraMap R S ∘ a) :=
  (affineAlgebraPointEquiv (R := R) (Coordinate a) S).trans (algebraPoints a S)

/-- The representing bijections commute with every map of test algebras
on the entire underlying sequence. -/
theorem points_natural {T : Type u} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (p : specOver (k := R) S ⟶ scheme a) :
    (pointsEquiv a T (specOverMap g ≫ p)).val =
      (changeRing g.toRingHom (pointsEquiv a S p)).val := by
  change (algebraPoints a T (affineAlgebraPointEquiv _ _ (_ ≫ p))).val = _
  rw [affineAlgebraPointEquiv_precomp]
  rfl

/-- In particular these are exactly the parameter-fixed semantic arrows. -/
def represented :
    (specOver (k := R) S ⟶ scheme a) ≃
      (SemanticChanges.AffineProtocol.fixedModel S (fun _ => 0) ⟶
        SemanticChanges.AffineProtocol.fixedModel S (algebraMap R S ∘ a)) :=
  (pointsEquiv a S).trans (arrows _).symm

end SHIGURE.Protocol
