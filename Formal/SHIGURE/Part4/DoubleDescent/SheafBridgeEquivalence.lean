import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeRound
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeMaps

/-! # The declaration presentation and Chapter 4 agree as categories -/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

/-- Interpret on the whole signature, keeping the original maps on carriers. -/
def interpretation (B : Scheme.{u}) (U : DeclarationContext P) :
    LocalData B U ⥤ Whole B U where
  obj := realize
  map := onMaps
  map_id _ := SheafStructure.Hom.ext rfl
  map_comp _ _ := SheafStructure.Hom.ext rfl

/-- Theorem 10.3 uses the whole category of primitive sheaf structures. -/
theorem isEquivalence (B : Scheme.{u}) (U : DeclarationContext P) :
    (interpretation B U).IsEquivalence where
  faithful := ⟨fun {A C} => (homEquiv A C).injective⟩
  full := ⟨fun {A C} => (homEquiv A C).surjective⟩
  essSurj := ⟨fun A => ⟨decompose A, ⟨eqToIso (realize_decompose A)⟩⟩⟩

/-- The original declaration comparison with its source changed to Chapter 4. -/
def fromWhole (B : Scheme.{u}) (K : DeclarationCover U) :=
  letI := isEquivalence B U
  (interpretation B U).inv ⋙ DeclFields.comparison (rules B P) K

/-- Objects and arbitrary structure maps descend in the presentation of Chapter 4. -/
theorem fromWhole_isEquivalence (B : Scheme.{u}) (K : DeclarationCover U) :
    (fromWhole B K).IsEquivalence := by
  letI := isEquivalence B U
  letI := SheafDecl.isEquivalence B K
  unfold fromWhole
  infer_instance

/-- Restoring the declaration presentation identifies this comparison naturally
with the original restriction, including its action on noninvertible arrows. -/
def comparisonIso (B : Scheme.{u}) (K : DeclarationCover U) :
    interpretation B U ⋙ fromWhole B K ≅ DeclFields.comparison (rules B P) K := by
  letI := isEquivalence B U
  let F := interpretation B U
  let G := DeclFields.comparison (rules B P) K
  exact (CategoryTheory.Functor.associator F F.inv G).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight F.asEquivalence.unitIso.symm G ≪≫ G.leftUnitor

end SHIGURE.SheafBridge
