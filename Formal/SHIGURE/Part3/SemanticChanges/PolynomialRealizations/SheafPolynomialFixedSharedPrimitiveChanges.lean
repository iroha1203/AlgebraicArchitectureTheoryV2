import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedComparisonComponents
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveStateMaps

/-! # Primitive polynomial changes over a prescribed shared model

## Implementation notes

Construction 7.5 in the polynomial mode of Setting 7.1 uses the original
index arrow and its chosen restricted interpretation. Keeping the arrow
as the first coordinate retains parallel arrows even when their induced
interpretations coincide. The primitive equations are tested over all
schemes, without a degree bound.
-/

noncomputable section

universe u j h
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} {data : SharedModels X K}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable (U : NamedContext D K)

/-- Construction 7.5. Original maps preserving the primitive equations
on tests and acting by transported identities on the named shared sorts
parametrize the whole Hom in the fixed category. -/
abbrev PrimitiveFixedChange (A B : FixedTotal D U data) :=
    (Σ f : A.val.base ⟶ B.val.base,
      { H : PrimitiveStateMap (U.ctx.property.representative f).restrictedInterpretation
          A.val.fiber B.val.fiber //
        ∀ s : K.SortType, ∃ e, H.onSort ((U.names A.val.base).val.onSort s) = eqToHom e })

/-- Construction 7.5 assembles the original indexed arrow with these carrier maps. -/
def assemble {A B : FixedTotal D U data} (H : PrimitiveFixedChange D U A B) : A ⟶ B :=
  ⟨⟨H.1, H.2.val.toHom⟩, (fixes_iff (totalReduct D U X) A B _).1
    ((fixes_iff_transport D U (A := A) (B := B) ⟨H.1, H.2.val.toHom⟩).2 H.2.property)⟩

/-- Construction 7.5 recovers the index arrow and its primitive maps on tests. -/
def recover {A B : FixedTotal D U data} (H : A ⟶ B) : PrimitiveFixedChange D U A B :=
  ⟨H.val.base, PrimitiveStateMap.ofHom H.val.fiber,
    (fixes_iff_transport D U (A := A) (B := B) H.val).1
      ((fixes_iff (totalReduct D U X) A B _).2 H.property)⟩

/-- Construction 7.5 gives an equivalence for arbitrary fixed endpoints. -/
def primitiveFixedHomEquiv (A B : FixedTotal D U data) :
    PrimitiveFixedChange D U A B ≃ (A ⟶ B) where
  toFun := assemble D U
  invFun := recover D U
  left_inv := by
    rintro ⟨f, H, hfix⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    exact PrimitiveStateMap.ofHom_toHom H
  right_inv H := by
    apply Subtype.ext
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    simp only [eqToHom_refl, Category.comp_id]

end SHIGURE.PolynomialRealizations.FixedShared
