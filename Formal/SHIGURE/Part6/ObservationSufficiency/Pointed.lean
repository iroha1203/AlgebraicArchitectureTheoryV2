import Formal.SHIGURE.Part6.ObservationSufficiency.Sections
import Mathlib.CategoryTheory.Elements

/-! # Pointed states and permitted marks

Construction 20.1. Objects are pairs. An arrow is precisely a map of
realizations whose action on states sends the first chosen state to the
second. For the family of isomorphisms these categories are groupoids.

## Implementation notes

The category of elements supplies the projection including its action on
arrows. Restricting the state functor to permitted marks before taking
elements keeps membership in the word domain available definitionally.
-/

open CategoryTheory
universe u v w t
namespace SHIGURE.Query

variable {σ : Signature.{u}} {U : Type v} [Category.{w} U] (A : U ⥤ Structure σ)
  {s t : σ.SortType} (p : OperationWord σ s t)

/-- The projection from pointed states to realizations. -/
abbrev pointedStates (s : σ.SortType) : (states A s).Elements ⥤ U :=
  CategoryOfElements.π (states A s)

/-- The family of marks for a word, with its domain and action specified. -/
structure Marks where
  /-- Allowed states at each input. -/
  allowed : ∀ i, Set ((A.obj i).carrier s)
  /-- The marked word is defined. -/
  inside : ∀ i, allowed i ⊆ p.domain (A.obj i)
  /-- Input maps preserve permitted marks. -/
  stable : ∀ {i j} (f : i ⟶ j) ⦃x⦄, x ∈ allowed i → (states A s).map f x ∈ allowed j

namespace Marks
variable {A p} (M : Marks A p)

/-- The restricted family, with the action induced by the state functor. -/
def family : U ⥤ Type u where
  obj i := M.allowed i
  map f x := ⟨(states A s).map f x.val, M.stable f x.property⟩
  map_id i := by
    funext x
    exact Subtype.ext (FunctorToTypes.map_id_apply (states A s) x.val)
  map_comp f g := by
    funext x
    exact Subtype.ext (FunctorToTypes.map_comp_apply (states A s) f g x.val)

/-- The action of each realization isomorphism is a bijection on marks. -/
def transport {i j : U} (φ : i ≅ j) : M.family.obj i ≃ M.family.obj j :=
  (M.family.mapIso φ).toEquiv

/-- The map forgetting just the chosen mark. -/
abbrev projection : M.family.Elements ⥤ U := CategoryOfElements.π M.family

/-- Its image is precisely the family with at least one allowed mark. -/
theorem mem_range_projection (i : U) :
    i ∈ Set.range M.projection.obj ↔ Nonempty (M.allowed i) := by
  constructor
  · rintro ⟨⟨j, x⟩, rfl⟩
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨⟨i, x⟩, rfl⟩

variable {O : Type t} (o : ∀ i, (A.obj i).carrier t → O)
  (comm : ∀ {i j} (f : i ⟶ j) y, o j ((states A t).map f y) = o i y)

/-- Equation (20.1) evaluated at the specified mark. -/
noncomputable def reading (i : U) (x : M.family.obj i) : O :=
  readWord p (A.obj i) (o i) ⟨x.val, M.inside i x.property⟩

include comm in
/-- The diagram for marked readings commutes before any mark is forgotten. -/
theorem reading_map {i j : U} (f : i ⟶ j) (x : M.family.obj i) :
    M.reading o j (M.family.map f x) = M.reading o i x :=
  readWord_map p (show StructureMap _ _ from A.map f) (o i) (o j) id (comm f)
    ⟨x.val, M.inside i x.property⟩ ⟨_, M.inside j (M.stable f x.property)⟩ rfl

/-- The marked query exists even if some of the fibers are empty. -/
noncomputable def marked : M.family.Elements ⥤ Discrete O where
  obj x := ⟨M.reading o x.1 x.2⟩
  map {x y} f := Discrete.eqToHom' ((M.reading_map o comm f.val x.2).symm.trans
    (congrArg (M.reading o y.1) f.property))

/-- Forgetting all marks factors the marked observation through the
projection on the nose. -/
theorem marked_factors (inh : ∀ i, Nonempty (M.family.obj i))
    (same : ∀ i x y, M.reading o i x = M.reading o i y) :
    M.marked o comm = M.projection ⋙ observation
      (forgetMarks M.family (M.reading o) (M.reading_map o comm) inh same) := by
  refine Functor.ext ?_ ?_
  · intro x
    exact congrArg Discrete.mk
      (forgetMarks_apply M.family (M.reading o) (M.reading_map o comm) inh same x.1 x.2)
  · intros
    exact Subsingleton.elim _ _

end Marks
end SHIGURE.Query
