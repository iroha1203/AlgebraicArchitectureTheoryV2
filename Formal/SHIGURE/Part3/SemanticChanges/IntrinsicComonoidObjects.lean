import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicPrimitivePrograms

/-!
# Structural choices as standard comonoid objects

The structural circuit data are the counit and comultiplication of a
mathlib `ComonObj` in the given monoidal category. The chosen structure
is definitionally the same object in the structural and mathlib APIs.
-/

open CategoryTheory
open scoped MonoidalCategory

universe u v

namespace SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Read the selected structural object as a mathlib comonoid. -/
def Comonoid.toComonObj {X : C} (m : Comonoid X) : ComonObj X := m

/-- Use a mathlib comonoid as the selected structural object. -/
def Comonoid.ofComonObj {X : C} (m : ComonObj X) : Comonoid X := m

/-- The structural and standard comonoid objects are definitionally identical. -/
def Comonoid.equiv (X : C) : Comonoid X ≃ ComonObj X := Equiv.refl _

/-- Commuting the two copies is the mathlib cocommutativity condition on
the identical diagonal in the specified symmetry. -/
theorem Comonoid.commutes_iff [SymmetricCategory C] {X : C} (m : Comonoid X) :
    (letI := m; Commutes X) ↔ (letI := Comonoid.toComonObj m; Nonempty (IsCommComonObj X)) := by
  letI := m
  change Commutes X ↔ Nonempty (IsCommComonObj X)
  constructor
  · intro h
    exact ⟨⟨h⟩⟩
  · rintro ⟨h⟩
    letI := h
    exact IsCommComonObj.comul_comm X

/-- A structural input map preserves copy and discard exactly when it is
a morphism of the corresponding mathlib comonoid objects. -/
theorem Comonoid.preserves_iff {X Y : C} (m : Comonoid X) (n : Comonoid Y) (f : X ⟶ Y) :
    (letI := m; letI := n; PreservesComonoid f) ↔
      (letI := Comonoid.toComonObj m; letI := Comonoid.toComonObj n; IsComonHom f) := by
  letI := m
  letI := n
  change PreservesComonoid f ↔ IsComonHom f
  constructor
  · rintro ⟨he, hd⟩
    exact ⟨he, hd⟩
  · intro h
    letI := h
    exact ⟨IsComonHom.hom_counit f, IsComonHom.hom_comul f⟩

end SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic
