import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointDatum
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRefinementComparisonComponent

/-!
# The actual comparison of the refined datum with the original generated model

## Implementation notes

Use the refinement of the existing datum and the whole comparison to the refined pullback of
its descended model. This uses the original coarse counit on each member. Choosing a new
global model for the refined cover would change the representative used by the original
readout.
-/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
open SchemeDescent RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F
local notation "A" => polynomialDescendedModel E rank d cover D
local notation "P" => sheafPolynomialModelsPseudofunctor (equationTheory E) rank d

/-- The actual chart map refines the original member over the identity of the base. -/
private theorem frameRefinementTriangle (i : (Cᵣ).I₀) :
    sharedEndpointFrameMap E rank d cover D F i ≫ cover.f i.1 =
    (Cᵣ).f i ≫ 𝟙 X :=
  (sharedEndpointFrameMap_comp E rank d cover D F i).trans (Category.comp_id _).symm

/-- Descend the original source comparison along the true refinement,
using the actual identity and composition isomorphisms of pullback. -/
noncomputable def sharedEndpointRefinedDatumIso :
    (fppfPolynomialComparison (equationTheory E) rank d Cᵣ).obj A ≅ Dᵣ := by
  let index (i : (Cᵣ).I₀) : cover.I₀ := i.1
  let chart (i : (Cᵣ).I₀) : (Cᵣ).X i ⟶ cover.X (index i) :=
    sharedEndpointFrameMap E rank d cover D F i
  let w (i : (Cᵣ).I₀) : chart i ≫ cover.f (index i) = (Cᵣ).f i ≫ 𝟙 X :=
    frameRefinementTriangle E rank d cover D F i
  let ref : FppfPolynomialDescentData (equationTheory E) rank d cover ⥤
      FppfPolynomialDescentData (equationTheory E) rank d Cᵣ :=
    DescentData.pullFunctor P (f := cover.f) (f' := (Cᵣ).f) (p := 𝟙 X) (α := index) (p' := chart) w
  let bc := (DescentData.toDescentDataCompPullFunctorIso P (f := cover.f) (f' := (Cᵣ).f)
    (p := 𝟙 X) (α := index) (p' := chart) w).symm.app A
  exact (fppfPolynomialComparison (equationTheory E) rank d Cᵣ).mapIso (A).pullbackIdIso.symm ≪≫
    bc ≪≫ ref.mapIso (polynomialDescendedComparisonIso E rank d cover D)

/-- Its chart component is exactly the previously constructed coarse-counit readout on the refinement. -/
theorem sharedEndpointRefinedDatumIso_hom (i : (Cᵣ).I₀) :
    (sharedEndpointRefinedDatumIso E rank d cover D F).hom.hom i =
      (sharedEndpointRefinedSourceCounit E rank d cover D F i).hom := by
  let g := sharedEndpointFrameMap E rank d cover D F i
  let f := cover.f i.1
  let old := (polynomialDescendedLocalModelIso E rank d cover D i.1).hom
  let w := frameRefinementTriangle E rank d cover D F i
  have h :
      (sharedEndpointRefinedDatumIso E rank d cover D F).hom.hom i =
      (sheafPolynomialModelPullback ((Cᵣ).f i)).map (A).pullbackIdIso.inv ≫
        (Cat.Hom.toNatIso ((P).isoMapOfCommSq (CommSq.mk w).op.toLoc)).hom.app A ≫
        (sheafPolynomialModelPullback g).map old := rfl
  rw [h, ← Category.assoc]
  exact congrArg (fun k => k ≫ (sheafPolynomialModelPullback g).map old)
    (refinementComparisonComponent_hom P f g A)

end SHIGURE.PolynomialRealizations
