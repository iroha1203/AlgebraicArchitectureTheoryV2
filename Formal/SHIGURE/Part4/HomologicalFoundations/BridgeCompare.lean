import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeStandard
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeConstant
import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelAxis

/-! # The constant family at the other end of the comparison (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Grid AlgebraicTopology Opposite Simplicial
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The second augmentation lands in the constant family of the standard
absolute complex because every tower is over the fixed coefficient ring. -/
def fixed : Functor.curry.obj (resolution f) ⋙ inner A ⟶
    (Functor.const SimplexCategoryᵒᵖ).obj (standard A) where
  app p := toStandard ((Functor.curry.obj (resolution f)).obj p)
  naturality _ _ g := (toStandard_natural ((Functor.curry.obj (resolution f)).map g)).trans
    (Category.comp_id _).symm

/-- Its components are the second projections of the inner totals. -/
theorem fixed_app (i : ℕ) :
    (fixed f).app (op ⦋i⦌) = toStandard (Relabel.vertical f i) := rfl

/-- Even after the second totalization this is a quasi-isomorphism. -/
theorem fixed_quasiIso : QuasiIso ((assemble A).map (fixed f)) :=
  assemble_quasiIso (fixed f)
    (fun i j => by rw [fixed_app]; exact standard_surjective f i j)
    (fun i => by rw [fixed_app]; exact standard_quasiIso f i)

/-- Compose the second projection with the collapse of the constant
direction and identify the resulting complex in every degree. -/
def compare : source f ⟶ (alternatingFaceMapComplex _).obj (Cotangent.forms A) :=
  (assemble A).map (fixed f) ≫ Bridge.collapse (standard A) ≫
    ((alternatingFaceMapComplex _).mapIso (Relabel.pointIso A)).hom

/-- The second comparison reaches the alternating absolute resolution. -/
theorem compare_quasiIso : QuasiIso (compare f) := by
  haveI := fixed_quasiIso f
  haveI := Bridge.collapse_quasiIso (standard A)
  unfold compare
  infer_instance

end SHIGURE.Transitivity.Bridge
