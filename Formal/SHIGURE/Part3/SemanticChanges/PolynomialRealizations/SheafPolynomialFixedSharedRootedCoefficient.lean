import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedDatumRebase
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Scheme pullback at a prescribed rooted shared datum -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)

/-- The prescribed datum over a scheme above the original root. -/
def rootedData (S : Over X) : SharedModels S.left K :=
  (SharedModels.pullback S.hom).obj data

/-- Direct and iterated pullback of the actual original datum compare by its
native pullback compositor and the triangle of the scheme over the root. -/
def rootedDataMap {S T : Over X} (f : T ⟶ S) :
    (SharedModels.pullback f.left).obj (rootedData data S) ≅ rootedData data T :=
  (SharedModels.pullbackComp S.hom f.left).app data ≪≫
    eqToIso (congrArg (fun q => (SharedModels.pullback q).obj data) (Over.w f))

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Pullback of an arbitrary fixed total model, refixed at the prescribed
datum over the target scheme. -/
def rootedCoefficientTotal (U : NamedContext D K) {S T : Over X} (f : T ⟶ S) :
    FixedTotal D U (rootedData data S) ⥤ FixedTotal D U (rootedData data T) :=
  coefficientTotal D U f.left (rootedData data S) ⋙ rebaseTotal D U (rootedDataMap data f)

/-- Rooted coefficient change reads in the original total category by the
actual vertical refixing isomorphism at each model. -/
def rootedCoefficientTotalInclusion (U : NamedContext D K) {S T : Over X} (f : T ⟶ S) :
    Functor.Fiber.fiberInclusion ⋙ totalCoefficientChange D U.ctx f.left ≅
      rootedCoefficientTotal data D U f ⋙ Functor.Fiber.fiberInclusion :=
  Functor.isoWhiskerLeft (coefficientTotal D U f.left (rootedData data S))
    (rebaseTotalInclusion D U (rootedDataMap data f))

/-- Undoing both endpoint refixes recovers the entire original coefficient
map, for every total arrow including arrows between distinct theory indices. -/
theorem rootedCoefficientTotal_nativeMap (U : NamedContext D K) {S T : Over X} (f : T ⟶ S)
    {A B : FixedTotal D U (rootedData data S)} (H : A ⟶ B) :
    let r := rootedCoefficientTotalInclusion data D U f
    r.hom.app A ≫ ((rootedCoefficientTotal data D U f).map H).val ≫ r.inv.app B =
      (totalCoefficientChange D U.ctx f.left).map H.val := by
  dsimp only
  let r := rootedCoefficientTotalInclusion data D U f
  have natural : (totalCoefficientChange D U.ctx f.left).map H.val ≫ r.hom.app B =
      r.hom.app A ≫ ((rootedCoefficientTotal data D U f).map H).val :=
    r.hom.naturality H
  change r.hom.app A ≫ _ ≫ r.inv.app B = _
  rw [← Category.assoc, ← natural, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

end SHIGURE.PolynomialRealizations.FixedShared
