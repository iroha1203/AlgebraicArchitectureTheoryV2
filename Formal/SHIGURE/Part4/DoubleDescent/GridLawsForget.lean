import Formal.SHIGURE.Part4.DoubleDescent.GridLawsLift

/-! # Forgetting Laws after reconstruction in Theorem 10.6

## Implementation notes

Fullness may choose a preimage separately in each category. To compare
the resulting arrows, forget the Laws in the local equations of `checked`.
The identifications there are the original ones, so uniqueness for the
primitive comparison determines each global arrow.
-/

noncomputable section
namespace SHIGURE.Reconstruction
open CategoryTheory
universe u v w t
variable {A : Type u} [Category.{v} A] {D : Type w} [Category.{t} D]
  {R : A ⥤ D} [R.IsEquivalence] (P : ObjectProperty A) (Q : ObjectProperty D)
  (test : ∀ B, P B ↔ Q (R.obj B)) (transport : ∀ {X Y}, (X ≅ Y) → Q X → Q Y)
  (F G : ∀ X, Lift R X)

/-- For any local map of Definition 10.4, the Law test and transport in
`checked` preserve descent even with different orders at the two ends. -/
theorem checked_descend {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    letI := TensorLaws.restrict_isEquivalence R P Q test transport
    ((checked P Q test transport F X).descend (checked P Q test transport G Y) f).hom =
      (F X.obj).descend (G Y.obj) f.hom := by
  letI := TensorLaws.restrict_isEquivalence R P Q test transport
  apply (F X.obj).unique (G Y.obj)
  exact congrArg (fun m => m.hom)
    ((checked P Q test transport F X).comm (checked P Q test transport G Y) f)

/-- Applying `checked_descend` to the local identity recovers the original
comparison of Theorem 10.6 under the inclusion of Law models. -/
theorem checked_xi (X : Q.FullSubcategory) :
    letI := TensorLaws.restrict_isEquivalence R P Q test transport
    P.ι.mapIso ((checked P Q test transport F X).xi (checked P Q test transport G X)) =
      (F X.obj).xi (G X.obj) := by
  apply Iso.ext
  exact checked_descend P Q test transport F G (𝟙 X)

/-- For a fixed Law model of Definition 10.4, faithfulness of the primitive
comparison identifies the trivialization from `checked` with the original one. -/
theorem checked_trivialization {X : Q.FullSubcategory} {T : P.FullSubcategory}
    (α : X ≅ (TensorLaws.restrict R P Q test).obj T) :
    letI := TensorLaws.restrict_isEquivalence R P Q test transport
    P.ι.mapIso ((checked P Q test transport F X).trivialization (T := T) α) =
      (F X.obj).trivialization (T := T.obj) (Q.ι.mapIso α) := by
  letI := TensorLaws.restrict_isEquivalence R P Q test transport
  apply (F X.obj).trivialization_unique (T := T.obj) (Q.ι.mapIso α)
  exact congrArg (fun m => m.hom)
    ((checked P Q test transport F X).map_trivialization_hom (T := T) α)

end SHIGURE.Reconstruction
