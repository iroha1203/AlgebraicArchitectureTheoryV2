import Formal.SHIGURE.Part4.DoubleDescent.GridCopyData
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsForget

/-! # The double comparison for the copying case of Theorem 10.6 -/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge FiniteCopy Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- A change of markings transports the finite local native models. -/
theorem split_transport {X Y : Double C K} (e : X ≅ Y) (h : localSplit C K X) :
    localSplit C K Y := by
  intro i a
  let F := (grid C K).localFamily (horizontal C K) (vertical C K)
  exact FiniteCopy.of_iso (Pi.isoApp (Pi.isoApp (F.mapIso e) i) a) (h i a)

variable [Finite U.Retained]
attribute [local instance] restrict_equiv

/-- Keep the full categories on the locally split objects with finite labels. -/
def copyRestriction :=
  TensorLaws.restrict (coeffStage C K).restrict (split (theory U))
    (localSplit C K) (split_detect C K)

/-- Double descent is effective for this copying realization, with all its arrows. -/
theorem copy_equiv : (copyRestriction C K).IsEquivalence :=
  TensorLaws.restrict_isEquivalence _ _ _ _ (split_transport C K)

/-- First descend coefficients, retaining the finite splitting. -/
def copyCU (X : (localSplit C K).FullSubcategory) : Lift (copyRestriction C K) X :=
  checked _ _ (split_detect C K) (split_transport C K) (CU C K) X

/-- First descend declarations, retaining the finite splitting. -/
def copyUC (X : (localSplit C K).FullSubcategory) : Lift (copyRestriction C K) X :=
  checked _ _ (split_detect C K) (split_transport C K) (UC C K) X

end SHIGURE.SheafGrid
