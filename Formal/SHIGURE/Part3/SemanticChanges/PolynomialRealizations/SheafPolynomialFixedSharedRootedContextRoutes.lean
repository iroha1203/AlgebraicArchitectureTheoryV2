import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientFixedContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficient

/-! # Evaluation of the two original rooted polynomial routes -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

/-- Restrict a comparison between two strict fibers by the same original
transport square, reading both restricted routes in the target total category. -/
private def whiskerFiberTransport {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    (p : B ⥤ E) (q : C ⥤ E) (L : B ⥤ C)
    (square : p ⋙ 𝟭 E = L ⋙ q) {d d' : E}
    (F : A ⥤ p.Fiber d) (G : A ⥤ p.Fiber d')
    (e : F ⋙ Functor.Fiber.fiberInclusion ≅ G ⋙ Functor.Fiber.fiberInclusion) :
    (F ⋙ transport p q L (𝟭 E) square d) ⋙ Functor.Fiber.fiberInclusion ≅
      (G ⋙ transport p q L (𝟭 E) square d') ⋙ Functor.Fiber.fiberInclusion :=
  Functor.isoWhiskerRight e L

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)
/-- Native interchange is induced by the original equality of the full total functors. -/
def totalCoefficientContextIso {Y Z : Scheme.{u}} (q : Z ⟶ Y) :
    polynomialChosenModeContextChange D inside.choose Y ⋙ totalCoefficientChange D U.ctx q ≅
      totalCoefficientChange D V.ctx q ⋙ polynomialChosenModeContextChange D inside.choose Z :=
  eqToIso (totalCoefficient_context D inside q)

variable {S T : Over X} (f : T ⟶ S)

local notation "restrict[" d "]" => restrictTotal D (data := d) inside
local notation "ambient[" s "]" => polynomialChosenModeContextChange D inside.choose (Comma.left s)
local notation "include[" C "," s "," d "]" =>
  Functor.Fiber.fiberInclusion (p := totalReduct D C (Comma.left s)) (S := d)
local notation "source" => rootedData data S
local notation "target" => rootedData data T
local notation "pulled" => Functor.obj (SharedModels.pullback (CommaMorphism.left f)) source

/-- Restriction then rooted pullback is read by the actual vertical refix
after restriction and ordinary coefficient change. -/
def rootedCoefficientContextLeftInclusion :
    (restrict[source] ⋙ coefficientTotal D U f.left source) ⋙ include[U, T, pulled] ≅
      (restrict[source] ⋙ rootedCoefficientTotal data D U f) ⋙ include[U, T, target] :=
  Functor.isoWhiskerLeft restrict[source] (rootedCoefficientTotalInclusion data D U f)

/-- Rooted pullback then restriction is read by restricting the actual
vertical refix after ordinary coefficient change. -/
def rootedCoefficientContextRightInclusion :
    type_of% (whiskerFiberTransport (totalReduct D V T.left) (totalReduct D U T.left)
      ambient[T] (total_reduct_context D inside T.left) (coefficientTotal D V f.left source)
      (rootedCoefficientTotal data D V f) (rootedCoefficientTotalInclusion data D V f)) :=
  whiskerFiberTransport (totalReduct D V T.left) (totalReduct D U T.left) ambient[T]
    (total_reduct_context D inside T.left) (coefficientTotal D V f.left source)
    (rootedCoefficientTotal data D V f) (rootedCoefficientTotalInclusion data D V f)

/-- Read the mixed comparison through both actual refixes and the original
complete coefficient/restriction square. -/
def rootedCoefficientContextInclusion :
    (restrict[source] ⋙ rootedCoefficientTotal data D U f) ⋙ include[U, T, target] ≅
      (rootedCoefficientTotal data D V f ⋙ restrict[target]) ⋙ include[U, T, target] :=
  (rootedCoefficientContextLeftInclusion data D inside f).symm ≪≫
    Functor.isoWhiskerRight
      (eqToIso (coefficientTotal_context D inside f.left source)) include[U, T, pulled] ≪≫
    rootedCoefficientContextRightInclusion data D inside f

end SHIGURE.PolynomialRealizations.FixedShared
