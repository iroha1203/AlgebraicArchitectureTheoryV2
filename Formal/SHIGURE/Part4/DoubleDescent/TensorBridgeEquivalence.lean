import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeWriteRound

/-! # Equivalence of the two tensor presentations in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort inclusion retained)
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

/-- Forget the auxiliary ambient modules, keeping all original carrier maps. -/
def fields (S : Scheme.{u}) (U : DeclarationContext P) :
    Whole S U ⥤ LocalData S U where
  obj := decompose
  map := homEquiv _ _
  map_id _ := DeclFields.hom_ext fun _ _ => rfl
  map_comp _ _ := DeclFields.hom_ext fun _ _ => rfl

/-- The comparison from the coefficient presentation is an equivalence. -/
theorem fields_isEquivalence (S : Scheme.{u}) (U : DeclarationContext P) :
    (fields S U).IsEquivalence where
  faithful := ⟨fun {A B} => (homEquiv A B).injective⟩
  full := ⟨fun {A B} => (homEquiv A B).surjective⟩
  essSurj := ⟨fun A => ⟨realize A, ⟨eqToIso (decompose_realize A)⟩⟩⟩

/-- The auxiliary modules may differ, so the other composite recovers
the original coefficient model by isomorphism. -/
def realizeIso (A : Whole S U) : realize (decompose A) ≅ A :=
  letI := fields_isEquivalence S U
  (fields S U).preimageIso (eqToIso (decompose_realize (decompose A)))

/-- Declaration comparison starting at the coefficient category. -/
def fromWhole (S : Scheme.{u}) (K : DeclarationCover U) :=
  fields S U ⋙ comparison (rules S P) K

/-- Every original sort map is retained on each patch that contains its name. -/
theorem fromWhole_map (K : DeclarationCover U) {A B : Whole S U} (f : A ⟶ B)
    (i : K.Index) (s : SortName (K.piece i)) :
    ((((fromWhole S K).map f).app i).app s.val s.property).hom =
      f.hom.hom.onSort (Sum.inl (includeSort (K.subset i) s)) := rfl

/-- Theorem 10.3 for all primitive tensor models, now with the source
used in coefficient descent, including relation and partial domain modules. -/
theorem fromWhole_isEquivalence (S : Scheme.{u}) (K : DeclarationCover U) :
    (fromWhole S K).IsEquivalence := by
  letI := fields_isEquivalence S U
  letI := TensorDecl.isEquivalence S K
  unfold fromWhole
  infer_instance

end SHIGURE.TensorBridge
