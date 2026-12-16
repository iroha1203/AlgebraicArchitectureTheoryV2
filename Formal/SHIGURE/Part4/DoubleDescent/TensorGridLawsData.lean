import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsSupports
import Formal.SHIGURE.Part4.DoubleDescent.TensorGridComparison
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsLift

/-! # Supported tensor Laws on the grid of Theorem 10.6

## Implementation notes

Each Law belongs to a closed support. Impose its equations and inclusions at each
cell containing that support, using the given base map on each coefficient chart. The primitive model and both of its
transition families are unchanged.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorSupport TensorBridge WholeContext.Presentation
attribute [local instance] TensorAxis.flat_member
universe u v w t a b d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)
open Reconstruction
variable {k : Type u} [CommRing k] {J : Type w} (c : S ⟶ Spec (CommRingCat.of k)) (L : J → Written k P)

/-- Read every supported Law at each cell of Definition 10.4. -/
def localLaws : ObjectProperty (Double C K) :=
  fun X => ∀ i a, satisfies (C.f a ≫ c) L (K.piece i) (X.obj.obj i a)

/-- An isomorphism of double data preserves all the supported tensor Laws. -/
theorem local_transport {X Y : Double C K} (e : X ≅ Y) (h : localLaws C K c L X) :
    localLaws C K c L Y := by
  intro i a
  let f := (grid C K).localFamily (horizontal C K) (vertical C K)
  exact satisfies_of_iso _ L (Pi.isoApp (Pi.isoApp (f.mapIso e) i) a) (h i a)

variable (joint : SupportCover.Together K (fun j => (L j).refs))

include joint in
/-- The joint support hypothesis of Setting 10.1 detects precisely the original
equations after the two actual restrictions of Theorem 10.6. -/
theorem laws_iff (A : Whole S U) :
    satisfies c L U A ↔ localLaws C K c L ((coeffStage C K).restrict.obj A) :=
  satisfies_iff_cells C c L K joint A

/-- Restriction to tensor models satisfying the specified Laws. -/
def lawRestriction :
    (satisfies c L U).FullSubcategory ⥤ (localLaws C K c L).FullSubcategory :=
  TensorLaws.restrict (coeffStage C K).restrict _ _ (laws_iff C K c L joint)

end SHIGURE.TensorGrid
