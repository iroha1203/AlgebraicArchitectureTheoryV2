import Formal.SHIGURE.Part6.ObservationSufficiency.Sections

/-! # Coefficient changes in the generated observation

Proposition 20.2 with a varying value functor. Arrows of the input
category may cover noninvertible maps of coefficient rings.

## Implementation notes

The state, word and Law sections already work for arbitrary arrows.
Here a natural transformation is the commuting readout and the product
has the action on each individual value sort. This form also works
after pulling the coefficient functors back to a category of inputs.
-/

open CategoryTheory
universe u v w t z
namespace SHIGURE.Query

variable {U : Type v} [Category.{w} U]
  {Y O : U ⥤ Type u}

/-- Read the selected quantity in the transported value sort. -/
abbrev readMoving (y : Y.sections) (r : Y ⟶ O) : O.sections :=
  (Functor.sectionsFunctor U).map r y

/-- Naturality sends each transported input value through that input's readout. -/
@[simp]
theorem readMoving_apply (y : Y.sections) (r : Y ⟶ O) (i : U) :
    (readMoving y r).val i = r.app i (y.val i) := rfl

/-- Equation (20.1) with its coefficient maps. -/
theorem readMoving_word {σ : Signature.{u}} {A : U ⥤ Structure σ}
    {s t : σ.SortType} (p : OperationWord σ s t)
    (x : (states A s).sections) (h : ∀ i, x.val i ∈ p.domain (A.obj i))
    (r : states A t ⟶ O) (i : U) :
    (readMoving (wordValue A p x h) r).val i =
      readWord p (A.obj i) (r.app i) ⟨x.val i, h i⟩ := rfl

/-- A changing codomain does not require a natural choice of mark. For
a forward coefficient change the image of any one mark suffices. -/
noncomputable def descendMoving {M : U ⥤ Type u} (q : M ⟶ O)
    (inh : ∀ i, Nonempty (M.obj i))
    (same : ∀ i x y, q.app i x = q.app i y) : O.sections := by
  have h := fun i => (unmarked_iff (q.app i)).mpr ⟨inh i, same i⟩
  exact ⟨fun i => (h i).choose, fun {i j} f =>
    ((h i).choose_spec.1.map (h j).choose_spec.1 (M.map f) (O.map f)
      (FunctorToTypes.naturality M O q f)).symm⟩

/-- The descended value is the actual reading at every permitted mark. -/
theorem descendMoving_apply {M : U ⥤ Type u} (q : M ⟶ O) (inh same) (i : U) (x : M.obj i) :
    q.app i x = (descendMoving q inh same).val i :=
  ((unmarked_iff (q.app i)).mpr ⟨inh i, same i⟩).choose_spec.1.2 x

variable {J : Type z} (V : J → U ⥤ Type t)

/-- Products of coefficient value functors. Identity and composition act
component by component by the original comparisons. -/
@[simps]
def valueProduct : U ⥤ Type (max z t) where
  obj i := ∀ j, (V j).obj i
  map f v j := (V j).map f (v j)
  map_id i := by
    funext v j
    exact FunctorToTypes.map_id_apply (V j) (v j)
  map_comp f g := by
    funext v j
    exact FunctorToTypes.map_comp_apply (V j) f g (v j)

/-- Joint naturality of all generated observations. -/
def bundleMoving (q : ∀ j, (V j).sections) : (valueProduct V).sections :=
  ⟨fun i j => (q j).val i, fun f => funext fun j => (q j).property f⟩

/-- Each reading is retained at its own index. -/
@[simp]
theorem bundleMoving_apply (q : ∀ j, (V j).sections) (i : U) (j : J) :
    (bundleMoving V q).val i j = (q j).val i := rfl

/-- The one-step and two-step comparisons of the generated reading
agree with the comparisons of its original components. -/
theorem bundleMoving_comp (q : ∀ j, (V j).sections)
    {i k l : U} (f : i ⟶ k) (g : k ⟶ l) (j : J) :
    (valueProduct V).map (f ≫ g) ((bundleMoving V q).val i) j =
      (V j).map g ((V j).map f ((q j).val i)) ∧
    (V j).map g ((V j).map f ((q j).val i)) = (q j).val l :=
  ⟨FunctorToTypes.map_comp_apply (V j) f g _, by rw [(q j).property f, (q j).property g]⟩

end SHIGURE.Query
