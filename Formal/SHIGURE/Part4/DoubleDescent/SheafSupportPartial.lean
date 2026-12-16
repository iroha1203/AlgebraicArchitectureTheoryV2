import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportTuple

/-!
# Restricting partial operations in the declaration descent of Theorem 10.3

## Implementation notes

The Chapter 4 reduct transports each section to the prescribed input list.
Writing this transport on sections lets us identify it with the forward
tuple isomorphism. Pulling back the domain and its value as one pair avoids
an extra choice of identification between the two domain sheaves.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}
variable {K L : Type u} (g : K → L) (A : L → ZariskiSheaf B)
  {Γ : List K} {Δ : List L}

/-- Sectionwise retyping used in the Chapter 4 reduct, with the target list
specified by the arity equality of Setting 10.1. -/
def atInputsHom (h : Γ.map g = Δ) : sheafTuple (A ∘ g) Γ ⟶ sheafTuple A Δ :=
  ⟨{ app := fun T => ↾fun x =>
       h ▸ (Assignment.mapSorts (X := fun l => (A l).val.obj T) g x)
     naturality := by
       subst Δ
       exact (renameTuple g A Γ).val.naturality }⟩

/-- The map on sections in the reduct is the forward identification of
input tuples used to recover the primitive in Theorem 10.3. -/
theorem atInputs_hom (h : Γ.map g = Δ) : atInputsHom g A h = (atInputs g A h).hom := by
  cases h
  rfl

/-- Pull back a partial operation of Setting 10.1 along an input map.
The value is evaluated only on the preimage of its declared domain. -/
private def pullPartial {X Y Z : ZariskiSheaf B} (p : PartialValue Y Z) (f : X ⟶ Y) :
    PartialValue X Z :=
  ⟨p.domain.preimage f, SheafPredicate.mapAlong f (P := p.domain.preimage f)
    (Q := p.domain) le_rfl ≫ p.value⟩

/-- For a retained symbol in Theorem 10.3, restriction to the smaller
context recovers both the designated subsheaf and the map defined on it. -/
theorem restrict_partial (h : U ≤ V) (A : LocalData B V) (p : Partial U) :
    (⟨(restrictDeclarations (inclusion h) (realize A)).partialDomain p,
      (restrictDeclarations (inclusion h) (realize A)).partialValue p⟩ : PartialValue _ _) =
      fullPartial ((res (rules B P) h).obj A) p := by
  have e := read_comp (includeSort (inside p.property)) (includeSort h) (slots A.carrier)
    (congrArg Arity.inputs ((inclusion (inside p.property)).partialArity ⟨p.val, SheafBridge.retained _⟩))
    (congrArg Arity.inputs ((inclusion h).partialArity p))
    (congrArg Arity.inputs ((inclusion (inside (h p.property))).partialArity ⟨p.val, SheafBridge.retained _⟩))
  rw [← atInputs_hom (includeSort h) (slots A.carrier)
    (congrArg Arity.inputs ((inclusion h).partialArity p))] at e
  exact congrArg (pullPartial (A.value _ (h p.property))) e

end SHIGURE.SheafSupport
