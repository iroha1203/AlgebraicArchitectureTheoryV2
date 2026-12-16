import Formal.SHIGURE.Part4.DoubleDescent.TensorRetainInputs

/-! # Reindexing a tensor primitive first to a piece and then to a declaration -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

variable {I J L M : Type u} (f : I → J) (g : J → L) (j : L → M) (E : M → S.Modules)

/-- Three ordered list identifications compose to the direct identification. -/
theorem three_inputs {x : List I} {y : List J} {z : List L} {w : List M}
    (h : x.map f = y) (k : y.map g = z) (l : z.map j = w)
    (t : x.map (j ∘ g ∘ f) = w) :
    (atInputs f (fun i => E (j (g i))) h).hom ≫
        (atInputs g (fun i => E (j i)) k).hom ≫ (atInputs j E l).hom =
      (atInputs (j ∘ g ∘ f) E t).hom := by
  have p : y.map (j ∘ g) = w := by rw [← List.map_map, k, l]
  rw [atInputs_comp g j E k l p]
  exact atInputs_comp f (j ∘ g) E h p t

/-- For an unchanged output, restricting a tensor operation precomposes
by the input comparison including the declared list equality. -/
theorem operation_shape (A : Arity L) (z : List M) (p : A.inputs.map j = z)
    (h : (⟨A.inputs.map j, j A.output⟩ : Arity M) = ⟨z, j A.output⟩)
    (q : tensorModules E z ⟶ E (j A.output)) :
    schemeOperationRestriction j E (a := A) h q = (atInputs j E p).hom ≫ q := by
  subst z
  rfl

end SHIGURE.TensorBridge
