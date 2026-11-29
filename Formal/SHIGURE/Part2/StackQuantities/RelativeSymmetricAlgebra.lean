import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCoherence
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraOnStack

/-! # The actual symmetric algebra of the quantity module

The quantity family's derived Cartesian coherence constructs the algebra
used by the residual geometry. These declarations retain their original
Main signatures and values.
-/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct Pseudofunctor.StrongTrans
universe u a b
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)
  (valid : P.Valid) (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid)

/-- Theorem 6.10: all scheme morphisms, including nonflat test maps,
have the tensor comparison for the original quantity module. -/
theorem StackQuantityProblem.quantitySheaf_cartesian
    :
    (P.quantitySheaf valid atlas atlas_valid).IsCartesian ∧ (P.quantitySheaf valid atlas atlas_valid).IsCoherent :=
  ⟨P.quantitySheaf_isCartesian valid atlas atlas_valid,
    P.quantitySheaf_isCoherent valid atlas atlas_valid⟩

/-- The symmetric algebra is formed as an actual sheaf of commutative
algebras on every test scheme. Its affine comparison is stated below. -/
def StackQuantityProblem.symmetricAlgebra (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid) : QuasiCoherentAlgebraOnStack F :=
  (P.quantitySheaf valid atlas atlas_valid).symmetricAlgebra
    (P.quantitySheaf_quasiCoherent valid atlas atlas_valid)
    (P.quantitySheaf_cartesian valid atlas atlas_valid).1
    (P.quantitySheaf_cartesian valid atlas atlas_valid).2

end SHIGURE.StackQuantities
