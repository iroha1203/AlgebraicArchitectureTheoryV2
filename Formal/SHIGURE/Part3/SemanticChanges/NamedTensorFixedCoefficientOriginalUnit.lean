import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberConsumers

/-!
# The original native model unit at the actual identity coefficient image

## Implementation notes

Keep the native scalar unit with its actual fixed coefficient image as source.
This lets the rooted concrete calculation use the precise original fixed model
as target. A comparison chosen from the model groupoid would not determine
its underlying scalar-unit map on the shared reduct.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}
  (names : Subsignature K P.signature) (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- The actual identity coefficient image compares to the original model through the native scalar unit. -/
def originalFixedModelScalarUnit (X : FixedModels names R data) :
    ((fixedCoefficientChange names (𝟙 R) data).obj X).val ≅ X.val :=
  (modelScalarUnit P R).app X.val

/-- The native model comparison induces the original scalar unit on the entire named datum. -/
theorem originalFixedModelScalarUnit_reduct (X : FixedModels names R data) :
    (fixedReduct names R).map (originalFixedModelScalarUnit names R data X).hom ≫
        eqToHom X.property =
      eqToHom ((fixedCoefficientChange names (𝟙 R) data).obj X).property ≫
        (fixedDataUnit R data).hom :=
  fixed_coefficient_unit_reduct_square names R data X

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
