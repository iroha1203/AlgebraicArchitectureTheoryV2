import Formal.SHIGURE.Part3.SemanticChanges.RetainedNerveSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullbackPseudofunctor

/-! # Coherent comparisons of coefficient families on all change nerves -/

universe u v w z

noncomputable section
namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges

variable {B : Type*} [Category* B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
  {G : Pseudofunctor (LocallyDiscrete B) Cat.{z,w}}

/-- Theorems 7.6 and 7.7. Use the given coefficient unit and composition
at each vertex, retaining all original edges and invertible comparisons. -/
def changeNerveFamilyComparison (e : FamilyComparison F G) (n : ℕ) :
    FamilyComparison (changeNerveFamily F n) (changeNerveFamily G n) where
  app a := changeNerveMap (e.app a) n
  naturality f := changeNerveMapIso (e.naturality f) n
  unit := by
    intro a X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [changeNerveFamily, changeNerveMap, changeNerveMapIso, changeNerveMapId,
      changeNerveMapComp] using e.unit a (X.of.obj i)
  composition := by
    intro a b c f g X
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [changeNerveFamily, changeNerveMap, changeNerveMapIso, changeNerveMapId,
      changeNerveMapComp] using e.composition f g (X.of.obj i)

/-- The restriction-first orientation of the actual nerve comparison. -/
theorem changeNerveFamilyComparison_square (e : FamilyComparison F G)
    {a b : B} (f : a ⟶ b) (n : ℕ) :
    retainedNerveSquare (e.app a) (G.map f.toLoc).toFunctor
      (F.map f.toLoc).toFunctor (e.app b) (e.naturality f).symm n =
      ((changeNerveFamilyComparison e n).naturality f).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  simp [retainedNerveSquare, changeNerveMapComp, changeNerveFamilyComparison, changeNerveMapIso]

end SHIGURE.SemanticChanges
