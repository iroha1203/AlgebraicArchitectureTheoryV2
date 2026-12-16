import Formal.SHIGURE.Part4.DoubleDescent.StrictMatchingData

/-! # Fixing actual models and arrow components in Proposition 10.10

## Implementation notes

Use all principal closed contexts as a declaration cover. It recovers
the prescribed interpretation and not just its isomorphism class.
Heterogeneous equality lets the tests compare the specified arrow
before its endpoints have been identified.
-/

noncomputable section
namespace SHIGURE.StrictMatching
open CategoryTheory DeclarationContext
open DeclFields (scope inside)
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}

/-- Every declaration occurs in its own principal context. -/
def scopes (U : DeclarationContext P) : DeclarationCover U where
  Index := {d // d ∈ U.declarations}
  piece i := scope i.val
  subset i := inside i.property
  covers {d} h := ⟨⟨d,h⟩, subset_closure {d} (Set.mem_singleton _)⟩

/-- Fix a model and one arrow on the declarations of the given ambient context. -/
def pin (X : Native U) {Y Z : Native U} (f : Y ⟶ Z) : Tests P where
  obj d A := ∀ h : scope d ≤ U, A = (Selected.modelRestriction h).obj X
  map d {_ _} m := ∀ h : scope d ≤ U, m ≍ (Selected.modelRestriction h).map f

variable (X : Native U) {Y Z : Native U} (f : Y ⟶ Z)

/-- Fixing the declarations fixes the entire native model. -/
theorem pin_iff (A : Native U) : fixed (pin X f) A ↔ A = X := by
  refine ⟨fun h => ?_, by rintro rfl; exact fun _ _ _ => rfl⟩
  let K := scopes U
  apply (K.existsUnique_ordinary_glue (K.ordinaryRead.obj X)).unique
  · intro i
    exact (h i.val i.property (K.subset i)).trans (K.ordinaryRead_obj X i).symm
  · exact fun i => (K.ordinaryRead_obj X i).symm

/-- Fixing the components fixes the entire map between the prescribed endpoints. -/
theorem pin_map_iff (g : Y ⟶ Z) : fixedMap (pin X f) g ↔ g = f := by
  refine ⟨fun h => ?_, by rintro rfl; exact fun _ _ _ => HEq.rfl⟩
  let K := scopes U
  apply (K.existsUnique_ordinary_assemble (A := Y) (B := Z) (K.ordinaryRead.map f)).unique
  · intro i
    exact (eq_of_heq (h i.val i.property (K.subset i))).trans (K.ordinaryRead_map f i).symm
  · exact fun i => (K.ordinaryRead_map f i).symm

end SHIGURE.StrictMatching
