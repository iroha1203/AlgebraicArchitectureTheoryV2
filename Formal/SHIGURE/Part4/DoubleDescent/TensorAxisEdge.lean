import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisBase

/-! # Reading a changed tensor transition in Definition 10.4

## Implementation notes

Read the three factors of the changed transition on a common module.
The two exchanges then disappear by their component formulas. Simply
omitting the two factors on tensor models would give mismatched
source and target objects.
-/

noncomputable section
namespace SHIGURE.TensorAxis
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge DomainCover
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U)

/-- On each common sort the declaration transition is just the pullback
of the previous one, for a flat coefficient change. -/
theorem edge_baseChange (f : T ⟶ S) [Flat f] (A : (retainedContext S P).Raw K) (i j : K.Index)
    (s : P.signature.SortType) (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    edge K ((baseChange K f).move A) i j s hi hj =
      (Scheme.Modules.pullback f).map (edge K A i j s hi hj) := by
  change 𝟙 _ ≫ (Scheme.Modules.pullback f).map (edge K A i j s hi hj) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The transition recovered from a global model in Theorem 10.6 is the
identity on each original module, regardless of the chosen comparison lift. -/
theorem edge_compare (A : Whole S U) (i j : K.Index)
    (s : P.signature.SortType) (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    edge K (((retainedContext S P).compare K).obj A).obj i j s hi hj =
      𝟙 (TensorDomains.carrier A.obj ⟨s,K.subset i hi⟩) :=
  eq_of_heq (retained_edge K A i j ⟨s,hi,hj⟩)

end SHIGURE.TensorAxis
