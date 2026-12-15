import Formal.SHIGURE.Part4.HomologicalFoundations.BaseNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseRow
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseModel

/-! # The first term of the transitivity sequence and derived scalar extension (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory AlgebraicTopology PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The lower row is the simplicial module of forms on the resolution of B
after extending scalars from B to A. -/
def lowerRowIso : Grid.row (resolution f ⋙ Tower.lower A) 0 ≅
    Cotangent.forms B ⋙ ModuleCat.extendScalars f.toRingHom :=
  NatIso.ofComponents (fun i => lowerIso f i.unop.len)
    (fun g => lowerIso_natural f g.unop.toOrderHom)

/-- The alternating complex after the vertical collapse. -/
def lowerAxisIso : lowerAxis f ≅ (alternatingFaceMapComplex _).obj
    (Cotangent.forms B ⋙ ModuleCat.extendScalars f.toRingHom) :=
  Grid.rowIso _ _ ≪≫ (alternatingFaceMapComplex _).mapIso (lowerRowIso f)

/-- The first map to the base change of the standard normalized complex. -/
def lowerComparison : (totalSequence f).X₁ ⟶ baseChangeModel f :=
  lowerProjection f ≫ (lowerAxisIso f).hom ≫ baseNormalize f

/-- The first term computes the derived extension without assuming flatness. -/
theorem lowerComparison_quasiIso : QuasiIso (lowerComparison f) := by
  haveI := lowerProjection_quasiIso f
  haveI := baseNormalize_quasiIso f
  unfold lowerComparison
  infer_instance

end SHIGURE.Transitivity
