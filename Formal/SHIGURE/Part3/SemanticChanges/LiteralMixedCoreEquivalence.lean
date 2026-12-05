import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCategoryEquivalence
import Mathlib.CategoryTheory.Core

/-! # Theorem 7.6 on the actual categorical cores

Taking mathlib's core of the actual category equivalence retains every
original object and each invertible comparison square. The comparison state
arrow itself remains arbitrary. The APIs below expose the underlying whole
isomorphism and both original endpoint maps in each direction.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6 core consequence: mathlib's core of the original whole category equivalence. -/
def comparisonCoreEquivalence (f : P ⟶ Q) (D : Structure K) :
    Core (ComparisonFixedModel f D) ≌
      Core (Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f)) :=
  (comparisonCategoryEquivalence f D).core

/-- Core-equivalence API: the forward functor is exactly the core of the original comparison functor. -/
theorem comparisonCoreEquivalence_functor (f : P ⟶ Q) (D : Structure K) :
    (comparisonCoreEquivalence f D).functor = (comparisonFunctor f D).core := rfl

/-- Core-equivalence API: every original mixed object remains present with its whole original comparison object. -/
theorem comparisonCoreEquivalence_obj_of (f : P ⟶ Q) (D : Structure K)
    (C : Core (ComparisonFixedModel f D)) :
    ((comparisonCoreEquivalence f D).functor.obj C).of = (comparisonFunctor f D).obj C.of := rfl

/-- Core-equivalence API: the whole source fixed model of every original object is retained. -/
theorem comparisonCoreEquivalence_obj_left (f : P ⟶ Q) (D : Structure K)
    (C : Core (ComparisonFixedModel f D)) :
    ((comparisonCoreEquivalence f D).functor.obj C).of.left = readSource f D C.of := rfl

/-- Core-equivalence API: the independent whole target fixed model of every original object is retained. -/
theorem comparisonCoreEquivalence_obj_right (f : P ⟶ Q) (D : Structure K)
    (C : Core (ComparisonFixedModel f D)) :
    ((comparisonCoreEquivalence f D).functor.obj C).of.right = readTarget f D C.of := rfl

/-- Core-equivalence API: the whole comparison state arrow, with no invertibility premise on it, is retained. -/
theorem comparisonCoreEquivalence_obj_hom (f : P ⟶ Q) (D : Structure K)
    (C : Core (ComparisonFixedModel f D)) :
    ((comparisonCoreEquivalence f D).functor.obj C).of.hom = comparisonStateHom f D C.of := rfl

/-- Core-equivalence API: every invertible original mixed arrow retains its whole comparison isomorphism. -/
theorem comparisonCoreEquivalence_map_iso (f : P ⟶ Q) (D : Structure K)
    {C C' : Core (ComparisonFixedModel f D)} (g : C ⟶ C') :
    ((comparisonCoreEquivalence f D).functor.map g).iso = (comparisonFunctor f D).mapIso g.iso := rfl

/-- Core-equivalence API: the forward underlying whole comma arrow is the original functor's map. -/
theorem comparisonCoreEquivalence_map_hom (f : P ⟶ Q) (D : Structure K)
    {C C' : Core (ComparisonFixedModel f D)} (g : C ⟶ C') :
    ((comparisonCoreEquivalence f D).functor.map g).iso.hom =
      (comparisonFunctor f D).map g.iso.hom := rfl

/-- Core-equivalence API: the underlying inverse whole comma arrow is also the original functor's map. -/
theorem comparisonCoreEquivalence_map_inv (f : P ⟶ Q) (D : Structure K)
    {C C' : Core (ComparisonFixedModel f D)} (g : C ⟶ C') :
    ((comparisonCoreEquivalence f D).functor.map g).iso.inv =
      (comparisonFunctor f D).map g.iso.inv := rfl

/-- Core-equivalence API: the forward square retains the whole original source endpoint map. -/
theorem comparisonCoreEquivalence_map_hom_left (f : P ⟶ Q) (D : Structure K)
    {C C' : Core (ComparisonFixedModel f D)} (g : C ⟶ C') :
    ((comparisonCoreEquivalence f D).functor.map g).iso.hom.left =
      readSourceMap f D g.iso.hom := rfl

/-- Core-equivalence API: the forward square retains the whole independent target endpoint map. -/
theorem comparisonCoreEquivalence_map_hom_right (f : P ⟶ Q) (D : Structure K)
    {C C' : Core (ComparisonFixedModel f D)} (g : C ⟶ C') :
    ((comparisonCoreEquivalence f D).functor.map g).iso.hom.right =
      readTargetMap f D g.iso.hom := rfl

/-- Core-equivalence API: the inverse square retains the whole original source endpoint map. -/
theorem comparisonCoreEquivalence_map_inv_left (f : P ⟶ Q) (D : Structure K)
    {C C' : Core (ComparisonFixedModel f D)} (g : C ⟶ C') :
    ((comparisonCoreEquivalence f D).functor.map g).iso.inv.left =
      readSourceMap f D g.iso.inv := rfl

/-- Core-equivalence API: the inverse square retains the whole independent target endpoint map. -/
theorem comparisonCoreEquivalence_map_inv_right (f : P ⟶ Q) (D : Structure K)
    {C C' : Core (ComparisonFixedModel f D)} (g : C ⟶ C') :
    ((comparisonCoreEquivalence f D).functor.map g).iso.inv.right =
      readTargetMap f D g.iso.inv := rfl

/-- Core-equivalence API: inverse assembly retains the entire original independent endpoint and semantic-arrow triple. -/
theorem comparisonCoreEquivalence_inverse_semanticData (f : P ⟶ Q) (D : Structure K)
    (X : Core (Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f))) :
    comparisonSemanticDataEquiv f D ((comparisonCoreEquivalence f D).inverse.obj X).of =
      ⟨X.of.left, X.of.right, X.of.hom⟩ :=
  comparisonCategoryEquivalence_inverse_semanticData f D X.of

/-- Core-equivalence API: every original core comma object is recovered by whole equality. -/
theorem comparisonCoreEquivalence_obj_inverse_obj (f : P ⟶ Q) (D : Structure K)
    (X : Core (Comma (𝟭 (P.fixedModels D)) (ClosedFixedTheory.pullback D f))) :
    (comparisonCoreEquivalence f D).functor.obj
      ((comparisonCoreEquivalence f D).inverse.obj X) = X := by
  cases X with
  | mk X => exact congrArg Core.mk (comparisonCategoryEquivalence_obj_inverse_obj f D X)

/-- Core-equivalence API: every original mixed core object is recovered by whole equality. -/
theorem comparisonCoreEquivalence_inverse_obj_obj (f : P ⟶ Q) (D : Structure K)
    (C : Core (ComparisonFixedModel f D)) :
    (comparisonCoreEquivalence f D).inverse.obj
      ((comparisonCoreEquivalence f D).functor.obj C) = C := by
  cases C with
  | mk C => exact congrArg Core.mk (comparisonCategoryEquivalence_inverse_obj_obj f D C)

end SHIGURE.SemanticChanges.LiteralMixed
