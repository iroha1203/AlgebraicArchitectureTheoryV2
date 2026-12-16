import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionOrders

/-! # Retaining marked reconstructions when imposing Laws in Theorem 10.6

## Implementation notes

Choosing a preimage by essential surjectivity of the restricted functor
would lose the relationship to the two orders of descent. Keep the given
preimage and its local identification. Only the proof that the object
satisfies the Laws must be supplied.
-/

noncomputable section
namespace SHIGURE.Reconstruction
open CategoryTheory
universe u v w t
variable {A : Type u} [Category.{v} A] {D : Type w} [Category.{t} D]
  {R : A ⥤ D} (P : ObjectProperty A) (Q : ObjectProperty D)
  (test : ∀ B, P B ↔ Q (R.obj B)) (transport : ∀ {X Y}, (X ≅ Y) → Q X → Q Y)

/-- Restrict any prescribed reconstruction to the Law models, without
changing the recovered object or the identification on the cover. -/
def checked (F : ∀ X, Lift R X) (X : Q.FullSubcategory) :
    Lift (TensorLaws.restrict R P Q test) X :=
  ⟨⟨(F X.obj).obj, (test _).mpr (transport (F X.obj).localIso.symm X.property)⟩,
    ObjectProperty.isoMk _ (F X.obj).localIso⟩

end SHIGURE.Reconstruction
