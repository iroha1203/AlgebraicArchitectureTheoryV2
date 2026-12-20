import Formal.SHIGURE.Part6.ObservationSufficiency.CoefficientChange
import Mathlib.CategoryTheory.Subfunctor.Basic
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
  /-- Permitted states, with transport induced by the original state functor. -/
  allowed : Subfunctor (states A s)
  /-- The marked word is defined. -/
  inside : ∀ i, allowed.obj i ⊆ p.domain (A.obj i)

namespace Marks
variable {A p} (M : Marks A p)

/-- The restricted family with the original action on states. -/
abbrev family : U ⥤ Type u := M.allowed.toFunctor

/-- The action of each realization isomorphism is a bijection on marks. -/
def transport {i j : U} (φ : i ≅ j) : M.family.obj i ≃ M.family.obj j :=
  (M.family.mapIso φ).toEquiv

/-- The map forgetting just the chosen mark. -/
abbrev projection : M.family.Elements ⥤ U := CategoryOfElements.π M.family

/-- Its image is precisely the family with at least one allowed mark. -/
theorem mem_range_projection (i : U) :
    i ∈ Set.range M.projection.obj ↔ Nonempty (M.allowed.obj i) := by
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
    ⟨x.val, M.inside i x.property⟩ ⟨_, M.inside j (M.allowed.map f x.property)⟩ rfl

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

section Moving
variable {B : U ⥤ Type u} (r : states A t ⟶ B)

/-- The marked word determines a natural transformation to a changing
value sort. Theorem 2.6 supplies the word comparison even over a
noninvertible coefficient change. -/
noncomputable def movingReading : M.family ⟶ B where
  app i x := readWord p (A.obj i) (r.app i) ⟨x.val, M.inside i x.property⟩
  naturality i j f := by
    funext x
    exact readWord_map p (show StructureMap _ _ from A.map f)
      (r.app i) (r.app j) (B.map f) (FunctorToTypes.naturality _ _ r f)
      ⟨x.val, M.inside i x.property⟩ ⟨_, M.inside j (M.allowed.map f x.property)⟩ rfl

/-- A component of the marked transformation evaluates the original word. -/
@[simp]
theorem movingReading_apply (i : U) (x : M.family.obj i) :
    (M.movingReading r).app i x =
      readWord p (A.obj i) (r.app i) ⟨x.val, M.inside i x.property⟩ := rfl

/-- The section over coefficients from a marked word. Its construction
uses no natural section of the input states. -/
noncomputable def movingQuery (inh : ∀ i, Nonempty (M.family.obj i))
    (same : ∀ i x y, (M.movingReading r).app i x = (M.movingReading r).app i y) :
    B.sections :=
  descendMoving (M.movingReading r) inh same

/-- Every representative computes this coefficient-wise common value. -/
theorem movingQuery_apply (inh same) (i : U) (x : M.family.obj i) :
    (M.movingQuery r inh same).val i =
      readWord p (A.obj i) (r.app i) ⟨x.val, M.inside i x.property⟩ :=
  (descendMoving_apply (M.movingReading r) inh same i x).symm

end Moving
end Marks
end SHIGURE.Query
