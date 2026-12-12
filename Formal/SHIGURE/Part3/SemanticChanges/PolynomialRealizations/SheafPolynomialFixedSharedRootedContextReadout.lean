import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextRoutes

/-! # Read the ordinary fixed polynomial context comparison in the native total category -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

/-- Reading equality-induced naturality through a functor reads its
canonical equality-induced comparison at the original object. -/
private theorem mapEqualityComponent {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (I : B ⥤ C) {F G : A ⥤ B} (e : F = G) (M : A) :
    I.map ((eqToIso e).hom.app M) = eqToHom (congrArg I.obj (Functor.congr_obj e M)) :=
  (congrArg (fun h => I.map h) (eqToHom_app e M)).trans (eqToHom_map I _)

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)
variable {S T : Over X} (f : T ⟶ S)

local notation "restrict[" d "]" => restrictTotal D (data := d) inside
local notation "ambient[" s "]" => polynomialChosenModeContextChange D inside.choose (Comma.left s)
local notation "include[" C "," s "," d "]" =>
  Functor.Fiber.fiberInclusion (p := totalReduct D C (Comma.left s)) (S := d)
local notation "source" => rootedData data S
local notation "target" => rootedData data T
local notation "pulled" => Functor.obj (SharedModels.pullback (CommaMorphism.left f)) source

/-- The ordinary fixed comparison reads as the same actual total context comparison. -/
theorem fixedContextComparison_native (A : FixedTotal D V source) :
    type_of% ((mapEqualityComponent include[U, T, pulled]
      (coefficientTotal_context D inside f.left source) A).trans
      (eqToHom_app (totalCoefficient_context D inside f.left) A.val).symm) :=
  (mapEqualityComponent include[U, T, pulled]
    (coefficientTotal_context D inside f.left source) A).trans
    (eqToHom_app (totalCoefficient_context D inside f.left) A.val).symm

end SHIGURE.PolynomialRealizations.FixedShared
