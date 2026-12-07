import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Restrict the original fixed-endpoint state isomorphism

The raw supported representatives include the fixed-side presentation and every
original external theory arrow. This core applies the actual whole functor
square to the same NaturalModels isomorphism; it imposes no equality of ranks
and therefore retains rectangular forward/reverse coordinates and zero ranks.
-/

universe u j h
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges

variable {J : Type j} [Category.{h} J]
  (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
  {C E : D.ClosedContextFamily} (inside : C ≤ E)
  {R : Type u} [CommRing R] {i t : J} (f : i ⟶ t)

/-- The fixed-side comparison is the original chosen representative's whole
context square, rather than a completed endpoint-square input. -/
def fixedModelSquare :
    interpretationPullbackFunctor (R := R) (E.property.representative f).restrictedInterpretation ⋙
      ContextFamilies.contextRestrictionFunctor (inside i) ≅
    ContextFamilies.contextRestrictionFunctor (inside t) ⋙
      interpretationPullbackFunctor (C.property.representative f).restrictedInterpretation :=
  eqToIso (ContextFamilies.chosenRepresentative_context_square (R := R) D inside f)

variable (A : NaturalModels R (Selected.theory (E.val i)))
  (a : NaturalModels R (Selected.theory (E.val t)))
  (α : A ≅ (interpretationPullbackFunctor
    (E.property.representative f).restrictedInterpretation).obj a)

/-- Restrict the same original external identification and both of its
inverse state maps. The raw closed-context support supplies its target. -/
def restrictFixedIso :
    (ContextFamilies.contextRestrictionFunctor (inside i)).obj A ≅
      (interpretationPullbackFunctor (C.property.representative f).restrictedInterpretation).obj
        ((ContextFamilies.contextRestrictionFunctor (inside t)).obj a) :=
  (ContextFamilies.contextRestrictionFunctor (inside i)).mapIso α ≪≫
    (fixedModelSquare D inside f).app a

/-- The forward map is exactly restriction of the original alpha followed
by the owning context-square comparison, with no chosen replacement map. -/
theorem restrictFixedIso_hom :
    (restrictFixedIso D inside f A a α).hom =
      (ContextFamilies.contextRestrictionFunctor (inside i)).map α.hom ≫
        (fixedModelSquare D inside f).hom.app a := rfl

/-- The reverse map retains the original alpha inverse, preceded by the
inverse of that same whole context square. -/
theorem restrictFixedIso_inv :
    (restrictFixedIso D inside f A a α).inv =
      (fixedModelSquare D inside f).inv.app a ≫
        (ContextFamilies.contextRestrictionFunctor (inside i)).map α.inv := rfl

/-- Every original commuting comparison of identifications still commutes
following actual restriction. This uses the original square equation only. -/
theorem restrictFixedIso_comparison
    (A' : NaturalModels R (Selected.theory (E.val i)))
    (a' : NaturalModels R (Selected.theory (E.val t)))
    (α' : A' ≅ (interpretationPullbackFunctor
      (E.property.representative f).restrictedInterpretation).obj a')
    (γ : A ⟶ A') (δ : a ⟶ a')
    (original : γ ≫ α'.hom = α.hom ≫
      (interpretationPullbackFunctor (E.property.representative f).restrictedInterpretation).map δ) :
    (ContextFamilies.contextRestrictionFunctor (inside i)).map γ ≫
        (restrictFixedIso D inside f A' a' α').hom =
      (restrictFixedIso D inside f A a α).hom ≫
        (interpretationPullbackFunctor (C.property.representative f).restrictedInterpretation).map
          ((ContextFamilies.contextRestrictionFunctor (inside t)).map δ) := by
  let B := ContextFamilies.contextRestrictionFunctor (R := R) (inside i)
  let F := interpretationPullbackFunctor (R := R) (E.property.representative f).restrictedInterpretation
  let F' := interpretationPullbackFunctor (R := R) (C.property.representative f).restrictedInterpretation
  let B' := ContextFamilies.contextRestrictionFunctor (R := R) (inside t)
  let η := fixedModelSquare (R := R) D inside f
  have natural := η.hom.naturality δ
  change B.map (F.map δ) ≫ η.hom.app a' = η.hom.app a ≫ F'.map (B'.map δ) at natural
  change B.map γ ≫ (B.map α'.hom ≫ η.hom.app a') =
    (B.map α.hom ≫ η.hom.app a) ≫ F'.map (B'.map δ)
  calc
    _ = B.map (γ ≫ α'.hom) ≫ η.hom.app a' := by rw [B.map_comp, Category.assoc]
    _ = B.map (α.hom ≫ F.map δ) ≫ η.hom.app a' := congrArg (fun q => B.map q ≫ η.hom.app a') original
    _ = B.map α.hom ≫ (B.map (F.map δ) ≫ η.hom.app a') := by rw [B.map_comp, Category.assoc]
    _ = B.map α.hom ≫ (η.hom.app a ≫ F'.map (B'.map δ)) := congrArg (fun q => B.map α.hom ≫ q) natural
    _ = _ := (Category.assoc _ _ _).symm

end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
