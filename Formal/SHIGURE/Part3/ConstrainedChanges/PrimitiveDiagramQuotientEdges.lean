import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveSetDiagramData

/-! # Original primitive quotient edges of arbitrary set diagrams

Theorem 8.12's changing-theory set presentation uses the existing primitive
representative quotient at every edge. Identity and composition are generated
from original primitive identity and horizontal H, with no new category.

Implementation notes: quotient composition is computed on the original
representatives. The existing whole-Hom classifier proves well-definedness
and the complete inverse laws. Thus no semantic composite or derivation tree
is stored as additional original diagram data.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges

variable {S T U : Theory.{u}} {A : Model S} {B : Model T} {C : Model U}

/-- The original raw identity family inserted into the existing primitive quotient. -/
def primitiveDiagramIdentityClass (A : Model S) : PrimitiveChangeQuotient A A :=
  PrimitiveChangeQuotient.mk (Interpretation.identity S) (primitiveIdentity A)

/-- Raw horizontal H respects the original primitive relation at both adjacent edges. -/
private theorem primitive_diagram_composite_related
    {x x' : PrimitiveChangeRepresentative A B} {y y' : PrimitiveChangeRepresentative B C}
    (hx : PrimitiveChangeRepresentative.Related x x') (hy : PrimitiveChangeRepresentative.Related y y') :
    PrimitiveChangeRepresentative.Related
      ⟨y.1.comp x.1, primitiveHorizontal x.2 y.2⟩
      ⟨y'.1.comp x'.1, primitiveHorizontal x'.2 y'.2⟩ := by
  apply (PrimitiveChangeRepresentative.related_iff_toTotalHom_eq _ _).2
  calc
    _ = x.toTotalHom ≫ y.toTotalHom := primitiveHorizontal_toTotalHom x.2 y.2
    _ = x'.toTotalHom ≫ y'.toTotalHom :=
      congrArg₂ (fun f g => f ≫ g)
        (PrimitiveChangeRepresentative.toTotalHom_eq_of_related hx)
        (PrimitiveChangeRepresentative.toTotalHom_eq_of_related hy)
    _ = _ := (primitiveHorizontal_toTotalHom x'.2 y'.2).symm

/-- Composition on primitive quotient classes is generated from the original translated middle H. -/
def primitiveDiagramCompositeClass (first : PrimitiveChangeQuotient A B)
    (second : PrimitiveChangeQuotient B C) : PrimitiveChangeQuotient A C :=
  Quotient.map₂ (fun (x : PrimitiveChangeRepresentative A B) (y : PrimitiveChangeRepresentative B C) =>
    ⟨y.1.comp x.1, primitiveHorizontal x.2 y.2⟩)
    (fun _ _ hx _ _ hy => primitive_diagram_composite_related hx hy) first second

/-- The original primitive identity quotient evaluates to the whole actual total identity. -/
theorem primitiveDiagramIdentityClass_toTotalHom (A : Model S) :
    (primitiveDiagramIdentityClass A).toTotalHom = 𝟙 (TotalModel.ofModel S A) :=
  PrimitiveSetDiagramData.primitive_identity_total A

/-- Composition of original primitive quotient classes evaluates to actual total composition with its original κ. -/
theorem primitiveDiagramCompositeClass_toTotalHom (first : PrimitiveChangeQuotient A B)
    (second : PrimitiveChangeQuotient B C) :
    (primitiveDiagramCompositeClass first second).toTotalHom = first.toTotalHom ≫ second.toTotalHom := by
  refine Quotient.inductionOn₂ first second ?_
  intro x y
  exact primitiveHorizontal_toTotalHom x.2 y.2

/-- Explicit original representatives retain their original raw horizontal composite in the quotient. -/
theorem primitiveDiagramCompositeClass_mk {i : Interpretation S T} {j : Interpretation T U}
    (H : PrimitiveModelMap i A B) (K : PrimitiveModelMap j B C) :
    primitiveDiagramCompositeClass (PrimitiveChangeQuotient.mk i H) (PrimitiveChangeQuotient.mk j K) =
      PrimitiveChangeQuotient.mk (j.comp i) (primitiveHorizontal H K) := rfl

/-- Reading the actual identity returns exactly the original primitive identity class. -/
theorem primitiveDiagramIdentityClass_readback (A : Model S) :
    PrimitiveChangeQuotient.ofTotalHom (𝟙 (TotalModel.ofModel S A)) = primitiveDiagramIdentityClass A := by
  apply PrimitiveChangeQuotient.toTotalHom_injective
  rw [PrimitiveChangeQuotient.toTotalHom_ofTotalHom, primitiveDiagramIdentityClass_toTotalHom]

/-- Reading an arbitrary actual composite agrees with raw quotient composition of its two original readings. -/
theorem primitiveDiagramCompositeClass_readback
    (f : TotalModel.ofModel S A ⟶ TotalModel.ofModel T B)
    (g : TotalModel.ofModel T B ⟶ TotalModel.ofModel U C) :
    primitiveDiagramCompositeClass (PrimitiveChangeQuotient.ofTotalHom f) (PrimitiveChangeQuotient.ofTotalHom g) =
      PrimitiveChangeQuotient.ofTotalHom (f ≫ g) := by
  apply PrimitiveChangeQuotient.toTotalHom_injective
  rw [primitiveDiagramCompositeClass_toTotalHom, PrimitiveChangeQuotient.toTotalHom_ofTotalHom,
    PrimitiveChangeQuotient.toTotalHom_ofTotalHom, PrimitiveChangeQuotient.toTotalHom_ofTotalHom]

end SHIGURE.ConstrainedChanges
