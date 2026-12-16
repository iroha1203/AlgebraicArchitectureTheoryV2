import Formal.SHIGURE.Part4.DoubleDescent.WholeContextComparison

/-! # Testing original declaration transitions on the common sorts

## Implementation notes

Use the components after the two endpoint comparisons. The morphisms
of fields are determined by the components on every retained sort.
On a triple the membership proofs on the three pairs are obtained
from membership in the original three patches.
-/

noncomputable section
namespace SHIGURE.WholeContext.Presentation
open CategoryTheory DeclFields
universe u v w t a b
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
  {R : Rules.{u,v,w,t} P C} {U : DeclarationContext P}
  (D : Presentation.{u,v,w,t,a,b} R) (K : DeclarationCover U)

/-- Read a single shared sort of a transition in Definition 10.4. -/
def component (A : D.Raw K) (i j : K.Index) (s : P.signature.SortType)
    (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    ((D.read (K.piece j)).obj (A.obj j)).carrier s hj ⟶
      ((D.read (K.piece i)).obj (A.obj i)).carrier s hi :=
  (((D.change K).move A).iso.hom (i,j)).app s ⟨hi,hj⟩

/-- Successive restrictions of a field map use identity comparisons. -/
private theorem pull_fields {V W Y Z : DeclarationContext P} {h : W ≤ V} {k : W ≤ Y}
    {A : Inclusion.Fiber (presheaf R) V} {B : Inclusion.Fiber (presheaf R) Y}
    (f : (Inclusion.res (presheaf R) h).obj A ⟶ (Inclusion.res (presheaf R) k).obj B)
    (g : Z ≤ W) : Inclusion.pull (presheaf R) f g = (res R g).map f := by
  change 𝟙 _ ≫ (res R g).map f ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Exactly the unit and triple equations at every common sort. -/
theorem valid_iff (A : D.Raw K) : D.valid K A ↔
    (∀ i s hi, D.component K A i i s hi hi = 𝟙 _) ∧
    ∀ i j k s hi hj hk, D.component K A j k s hj hk ≫ D.component K A i j s hi hj =
      D.component K A i k s hi hk := by
  constructor
  · intro h
    constructor
    · intro i s hi
      exact congrArg (atSort (R := R) (U := intersection K (i,i)) s ⟨hi,hi⟩).map (h.1 i)
    · intro i j k s hi hj hk
      let V := Inclusion.triple (Inclusion.Native.meets P) K.piece i j k
      have t := h.2 i j k
      simp only [pull_fields] at t
      exact congrArg (atSort (R := R) (U := V) s ⟨⟨hi,hj⟩,hk⟩).map t
  · intro h
    refine ⟨fun i => DeclFields.hom_ext fun s hs => h.1 i s hs.1, ?_⟩
    intro i j k
    simp only [pull_fields]
    exact DeclFields.hom_ext fun s hs => h.2 i j k s hs.1.1 hs.1.2 hs.2

/-- The declaration equations also hold after changing the local identifications. -/
theorem transport {A B : D.Raw K} (e : A ≅ B) (h : D.valid K A) : D.valid K B :=
  Inclusion.Nerve.transport ((D.change K).apply.mapIso e) h

/-- On a coefficient overlap only recovery of all morphisms is needed. -/
theorem fullyFaithful (M : Transport R) :
    (D.compare K ⋙ (D.valid K).ι).Full ∧ (D.compare K ⋙ (D.valid K).ι).Faithful := by
  letI := D.compare_equiv K M
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.WholeContext.Presentation
