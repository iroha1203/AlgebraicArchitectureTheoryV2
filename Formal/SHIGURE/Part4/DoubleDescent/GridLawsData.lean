import Formal.SHIGURE.Part4.DoubleDescent.GridLawsLift
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridComparison
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportNamed

/-! # Supported Laws on the actual sheaf grid of Definition 10.4 -/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying SheafSupport SheafBridge Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  {J : Type v} (L : J → Written P)

/-- Read each written Law whose closed support is present at the cell. -/
def localLaws : ObjectProperty (Double C K) :=
  fun X => ∀ i a, satisfies L (X.obj.obj i a)

/-- A marked isomorphism at any cell preserves the entire family of positive Laws. -/
theorem local_transport {X Y : Double C K} (e : X ≅ Y) (h : localLaws C K L X) :
    localLaws C K L Y := by
  intro i a j r
  let f := (grid C K).localFamily (horizontal C K) (vertical C K)
  exact SheafStructure.holdsLaw_of_iso (Pi.isoApp (Pi.isoApp (f.mapIso e) i) a) _ (h i a j r)

end SHIGURE.SheafGrid
