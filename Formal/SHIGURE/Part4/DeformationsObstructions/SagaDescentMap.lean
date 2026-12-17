import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingWords

/-! # Descent of the word comparison in Theorem 12.6

## Implementation notes

The quotient lift uses only vanishing on repair relations. Keeping this
step separate from completeness gives a natural comparison even when a
residual has no representative word.
-/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Reading
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}
variable (L : Reading P E)
variable (h : ∀ A, P.rel A ≤ (L.extend A).ker)

/-- The quotient lift on one region, using vanishing from equivariance. -/
def descendAt (A : Cᵒᵖ) : P.Group A →+ E.Ring A :=
  QuotientAddGroup.lift (P.rel A) (L.extend A) (h A)

/-- Evaluate the lift on any word representing a semantic coefficient. -/
theorem descendAt_project (A : Cᵒᵖ) (g : P.Word A) :
    L.descendAt h A (P.project A g) = L.extend A g := rfl

/-- The restriction square descends because both paths agree on words. -/
theorem descendAt_cut {A B : Cᵒᵖ} (f : A ⟶ B) (z : P.Group A) :
    L.descendAt h B (P.cut f z) = E.cut f (L.descendAt h A z) := by
  obtain ⟨g,rfl⟩ := P.project_onto A z
  rw [P.cut_project,descendAt_project,descendAt_project]
  exact DFunLike.congr_fun (L.extend_map f) g

/-- The comparison induced on the independent semantic quotient diagram. -/
def descend : P.semantic ⟶ E.coeff where
  app A := AddCommGrpCat.ofHom (L.descendAt h A)
  naturality _ _ f := AddCommGrpCat.ext (L.descendAt_cut h f)

/-- The diagram map evaluates a projected repair word by its free extension. -/
theorem descend_project (A : Cᵒᵖ) (g : P.Word A) :
    (L.descend h).app A (P.project A g) = L.extend A g :=
  L.descendAt_project h A g

/-- The comparison on free words factors through the semantic projection. -/
theorem projection_descend : P.projection ≫ L.descend h = L.comparison :=
  NatTrans.ext (funext fun A => AddCommGrpCat.ext (L.descend_project h A))

/-- Surjectivity of the projection forces the factorization on the whole diagram. -/
theorem descend_unique (T : P.semantic ⟶ E.coeff) (ht : P.projection ≫ T = L.comparison) :
    T = L.descend h := by
  apply NatTrans.ext
  funext A
  apply AddCommGrpCat.ext
  intro z
  obtain ⟨g,rfl⟩ := P.project_onto A z
  exact congrArg (fun F : P.words ⟶ E.coeff => F.app A g) ht

end Reading

end SHIGURE.Saga
