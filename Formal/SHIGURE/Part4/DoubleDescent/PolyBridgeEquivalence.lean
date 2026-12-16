import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeMaps
import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeWrite

/-! # Comparing bounded polynomial realization categories in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
open SheafBridge (includeSort inclusion)

universe u
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}

/-- The opposite composite keeps the same carriers, operations and quantities. -/
theorem realize_decompose (A : Whole r b S U) : realize (decompose A) = A := by
  apply SheafPolynomialModel.ext
  apply SheafPolynomialStructure.ext
  · rfl
  · apply heq_of_eq
    funext f
    exact congrArg Subtype.val (readValue_twice (totalIso A f).symm
      (inputs_finiteLocallyFree _ (slots (decompose A).carrier))
      (inputs_finiteLocallyFree _ (slots (cut (inside f.property) (decompose A).carrier)))
      (bundle A ((signature U).totalArity f).output).property
      (n := b.total f.val) ⟨A.str.total f, A.bounded.1 f⟩)
  · apply heq_of_eq
    funext q
    exact congrArg Subtype.val (readValue_twice (quantityIso A q).symm
      (inputs_finiteLocallyFree _ (slots (decompose A).carrier))
      (inputs_finiteLocallyFree _ (slots (cut (inside q.property) (decompose A).carrier)))
      (bundle A ((signature U).quantityArity q).output).property
      (n := b.quantity q.val) ⟨A.str.quantity q, A.bounded.2 q⟩)

variable (r b)

/-- Split the coefficient model into its declarations and the corresponding sort maps. -/
def fields (S : Scheme.{u}) (U : DeclarationContext P) :
    Whole r b S U ⥤ LocalData r b S U where
  obj := decompose
  map := homEquiv _ _
  map_id _ := DeclFields.hom_ext fun _ _ => rfl
  map_comp _ _ := DeclFields.hom_ext fun _ _ => rfl

/-- The comparison is fully faithful and essentially surjective. -/
theorem fields_isEquivalence (S : Scheme.{u}) (U : DeclarationContext P) :
    (fields r b S U).IsEquivalence where
  faithful := ⟨fun {A B} => (homEquiv A B).injective⟩
  full := ⟨fun {A B} => (homEquiv A B).surjective⟩
  essSurj := ⟨fun A => ⟨realize A, ⟨eqToIso (decompose_realize A)⟩⟩⟩

/-- Restriction from the coefficient model to declaration descent data. -/
def fromWhole (S : Scheme.{u}) (K : DeclarationCover U) :=
  fields r b S U ⋙ comparison (rules S P r b) K

/-- Each chart sees exactly the designated linear map. -/
theorem fromWhole_map (K : DeclarationCover U) {A B : Whole r b S U} (f : A ⟶ B)
    (i : K.Index) (s : SortName (K.piece i)) :
    ((((fromWhole r b S K).map f).app i).app s.val s.property).hom =
      f.onSort (includeSort (K.subset i) s) := rfl

/-- Theorem 10.3 for bounded polynomial primitives in the original coefficient category. -/
theorem fromWhole_isEquivalence (S : Scheme.{u}) (K : DeclarationCover U) :
    (fromWhole r b S K).IsEquivalence := by
  letI := fields_isEquivalence r b S U
  letI := PolyDecl.isEquivalence S P r b K
  unfold fromWhole
  infer_instance

end SHIGURE.PolyBridge
