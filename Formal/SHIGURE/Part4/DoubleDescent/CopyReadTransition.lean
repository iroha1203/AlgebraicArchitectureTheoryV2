import Formal.SHIGURE.Part4.DoubleDescent.CopyReadOverlap
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadPoint

/-! # Actual overlap identifications and recovery on a splitting chart -/

noncomputable section
namespace SHIGURE.CopyRead
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}
variable {W : DeclarationContext P} {A : Models U} {B : Models V} {a : W ≤ U} {b : W ≤ V}

/-- Evaluate the transition on a common context as an isomorphism of Chapter 3. -/
def transition (x : S) (e : restrictDeclarations (namesOfLE a) (copied S A) ≅
    restrictDeclarations (namesOfLE b) (copied S B)) : A.restrict a ≅ B.restrict b :=
  pointIso x (restriction S a A ≪≫ e ≪≫ (restriction S b B).symm)

/-- The arrow of the evaluated transition is the same pointwise arrow. -/
theorem transition_hom (x : S) (e : restrictDeclarations (namesOfLE a) (copied S A) ≅
    restrictDeclarations (namesOfLE b) (copied S B)) :
    (transition x e).hom = between x e.hom := rfl

/-- Evaluate the inverse transition at the same point. -/
theorem transition_inv (x : S) (e : restrictDeclarations (namesOfLE a) (copied S A) ≅
    restrictDeclarations (namesOfLE b) (copied S B)) :
    (transition x e).inv = between x e.inv := by
  change atPoint x ((_ ≫ _) ≫ _) = _
  rw [Category.assoc]
  rfl

/-- On a chart where the transition tables are constant, copying the evaluated
overlap arrow recovers its coefficient restriction on the nose. -/
theorem recover {T : Scheme.{u}} (g : T ⟶ S) (x : S)
    (m : restrictDeclarations (namesOfLE a) (copied S A) ⟶
      restrictDeclarations (namesOfLE b) (copied S B))
    (agree : ∀ (s : SortName W) (t : T),
      ConstSplit.read (m.onSort s) (g t) = ConstSplit.read (m.onSort s) x) :
    onOverlap (A := A) (B := B) (a := a) (b := b) T (between x m) =
      restrictStructureMap g m := by
  apply SheafStructure.Hom.ext
  funext s
  rw [onOverlap_onSort]
  change _ = ConstSplit.pull g (m.onSort s)
  apply ConstSplit.ext
  intro t
  rw [ConstSplit.read_constant, ConstSplit.read_pull, agree]
  exact funext (between_component x m s)

end SHIGURE.CopyRead
