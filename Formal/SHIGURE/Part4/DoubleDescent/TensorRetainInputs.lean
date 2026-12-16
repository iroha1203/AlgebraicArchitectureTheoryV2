import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeRead

/-! # Composing ordered input comparisons for Definition 10.4

## Implementation notes

There are two reindexings from a declaration scope, first to its selected
signature and then to the expanded one. Work with actual list equalities
at both ends, including the case of repeated sorts and empty tensors.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort retained)
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

variable {I J L : Type u} (f : I → J) (g : J → L) (E : L → S.Modules)

/-- The ordered tensor comparison is transitive under two changes of names. -/
theorem atInputs_comp {x : List I} {y : List J} {z : List L}
    (h : x.map f = y) (k : y.map g = z) (l : x.map (g ∘ f) = z) :
    (atInputs f (fun j => E (g j)) h).hom ≫ (atInputs g E k).hom =
      (atInputs (g ∘ f) E l).hom := by
  induction x generalizing y z with
  | nil =>
    subst y z
    exact Category.id_comp _
  | cons i x ih =>
    simp only [List.map_cons] at h l
    subst y
    simp only [List.map_cons] at k
    cases k
    have p : x.map (g ∘ f) = (x.map f).map g := (List.map_map ..).symm
    have step := ih (y := x.map f) (z := (x.map f).map g) rfl rfl p
    have cons {v : List L} (e : x.map (g ∘ f) = v) :
        (atInputs (g ∘ f) E (Γ := i :: x) (Δ := g (f i) :: v) (congrArg (List.cons (g (f i))) e)).hom =
          tensorModuleMap (𝟙 (E (g (f i)))) (atInputs (g ∘ f) E e).hom := by
      subst v
      rfl
    rw [cons p, ← step, ← Category.id_comp (𝟙 (E (g (f i)))), tensorModuleMap_comp]
    rfl

end SHIGURE.TensorBridge
