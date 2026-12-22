import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveCoefficientCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveBoundedCoherence

/-! # Towers of coefficient changes on bounded projective tables

## Implementation notes

The equality constraints for bounded semantic pullbacks can be checked
on the very same original carriers as for the variable-rank models.
The change of presentation then transports the two unit laws and the
associativity law to the actual graph functors.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory PolynomialRealizations

noncomputable section

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)

namespace NativePullback

variable {W X Y Z : Scheme.{u}}

/-- The original coefficient unit at the source on bounded sheaf models. -/
theorem bounded_id_left (f : Y ⟶ X) :
    sheafPolynomialModelPullbackComp (T := T) (n := rank) (d := d) (𝟙 X) f =
      Functor.isoWhiskerRight (sheafPolynomialModelPullbackId X)
        (sheafPolynomialModelPullback f) ≪≫ Functor.leftUnitor _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply SheafPolynomialHom.ext
  funext s
  exact congrArg (fun e => (e.hom.app (LocallyFreePolynomialModels.ofBounded A)).onSort s)
    (id_left (T := T) f)

/-- The original coefficient unit at the destination on bounded sheaf models. -/
theorem bounded_id_right (f : Y ⟶ X) :
    sheafPolynomialModelPullbackComp (T := T) (n := rank) (d := d) f (𝟙 Y) =
      Functor.isoWhiskerLeft (sheafPolynomialModelPullback f)
        (sheafPolynomialModelPullbackId Y) ≪≫ Functor.rightUnitor _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply SheafPolynomialHom.ext
  funext s
  exact congrArg (fun e => (e.hom.app (LocallyFreePolynomialModels.ofBounded A)).onSort s)
    (id_right (T := T) f)

/-- Three successive changes of coefficients respect every prescribed degree. -/
theorem bounded_assoc (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) :
    Functor.isoWhiskerRight (sheafPolynomialModelPullbackComp (T := T) (n := rank) (d := d) f g)
        (sheafPolynomialModelPullback h) ≪≫ sheafPolynomialModelPullbackComp (g ≫ f) h =
      Functor.associator (sheafPolynomialModelPullback f) (sheafPolynomialModelPullback g)
        (sheafPolynomialModelPullback h) ≪≫
          Functor.isoWhiskerLeft (sheafPolynomialModelPullback f)
            (sheafPolynomialModelPullbackComp g h) ≪≫ sheafPolynomialModelPullbackComp f (h ≫ g) := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply SheafPolynomialHom.ext
  funext s
  exact congrArg (fun e => (e.hom.app (LocallyFreePolynomialModels.ofBounded A)).onSort s)
    (assoc (T := T) f g h)

end NativePullback

namespace ModelTable

open Transport

section UnitComparisons

variable {C D L M : Type*} [Category C] [Category D] [Category L] [Category M]

/-- Contract the middle presentation when the first change is a unit up to isomorphism. -/
private theorem unit_first_change {a : L ⥤ C} {s : C ⥤ L}
    (e : a ⋙ s ≅ 𝟭 L) (p : s ⋙ a ≅ 𝟭 C)
    (unit : ∀ y, a.map ((insertIdentity e).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y) (F : C ⥤ D) (r : D ⥤ M)
    {I : C ⥤ C} (u : I ≅ 𝟭 _) {w : I ⋙ F ≅ F}
    (unitLaw : w = Functor.isoWhiskerRight u F ≪≫ Functor.leftUnitor _) :
    compositionSquare a I F p r ≪≫ changeSquare a w r =
      Functor.isoWhiskerRight (changeSquare a u s ≪≫ insertIdentity e) (a ⋙ F ⋙ r) ≪≫
        Functor.leftUnitor _ := by
  rw [unitLaw, changeSquare_trans, ← Iso.trans_assoc, ← compositionSquare_change_left,
    Iso.trans_assoc, unit_first e p unit, ← Iso.trans_assoc, ← Functor.isoWhiskerRight_trans]

/-- Use the destination presentation when the second change is the unit. -/
private theorem unit_second_change (a : L ⥤ C) (F : C ⥤ D)
    {r : D ⥤ M} {b : M ⥤ D} (h : b.FullyFaithful) (e : b ⋙ r ≅ 𝟭 M) (p : r ⋙ b ≅ 𝟭 D)
    (unit : ∀ y, b.map ((insertIdentity e).hom.app y) =
      (assemblySquare b (𝟭 D) p).hom.app y)
    {I : D ⥤ D} (u : I ≅ 𝟭 _) {w : F ⋙ I ≅ F}
    (unitLaw : w = Functor.isoWhiskerLeft F u ≪≫ Functor.rightUnitor _) :
    compositionSquare a F I p r ≪≫ changeSquare a w r =
      Functor.isoWhiskerLeft (a ⋙ F ⋙ r) (changeSquare b u r ≪≫ insertIdentity e) ≪≫
        Functor.rightUnitor _ := by
  rw [unitLaw, changeSquare_trans, ← Iso.trans_assoc, ← compositionSquare_change_right,
    Iso.trans_assoc, unit_second a F h e p unit, ← Iso.trans_assoc, ← Functor.isoWhiskerLeft_trans]

end UnitComparisons

variable {R S U L : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing L]

/-- The coefficient compositor with identity at the source is the transferred unit. -/
theorem boundedPullbackComp_id_left (f : Spec (.of S) ⟶ Spec (.of R)) :
    boundedPullbackComp T rank d (𝟙 (Spec (.of R))) f =
      Functor.isoWhiskerRight (boundedPullbackId R T rank d) (boundedPullback f T rank d) ≪≫
        Functor.leftUnitor _ :=
  unit_first_change (boundedAssemblyReading R T rank d) (boundedReadingAssembly R T rank d)
    bounded_triangle (sheafPolynomialModelPullback f) (boundedReading S T rank d)
    (sheafPolynomialModelPullbackId _) (NativePullback.bounded_id_left rank d f)

/-- The coefficient compositor with identity at the destination is the transferred unit. -/
theorem boundedPullbackComp_id_right (f : Spec (.of S) ⟶ Spec (.of R)) :
    boundedPullbackComp T rank d f (𝟙 (Spec (.of S))) =
      Functor.isoWhiskerLeft (boundedPullback f T rank d) (boundedPullbackId S T rank d) ≪≫
        Functor.rightUnitor _ :=
  unit_second_change (boundedAssembly R T rank d) (sheafPolynomialModelPullback f)
    (boundedFullyFaithful S T rank d) (boundedAssemblyReading S T rank d)
    (boundedReadingAssembly S T rank d) bounded_triangle
    (sheafPolynomialModelPullbackId _) (NativePullback.bounded_id_right rank d f)

/-- All three steps agree irrespective of the order of eliminating the
two middle presentations, at the specified ranks and degrees. -/
theorem boundedPullbackComp_assoc (f : Spec (.of S) ⟶ Spec (.of R))
    (g : Spec (.of U) ⟶ Spec (.of S)) (h : Spec (.of L) ⟶ Spec (.of U)) :
    Functor.isoWhiskerRight (boundedPullbackComp T rank d f g) (boundedPullback h T rank d) ≪≫
        boundedPullbackComp T rank d (g ≫ f) h =
      Functor.associator (boundedPullback f T rank d) (boundedPullback g T rank d)
        (boundedPullback h T rank d) ≪≫
          Functor.isoWhiskerLeft (boundedPullback f T rank d) (boundedPullbackComp T rank d g h) ≪≫
            boundedPullbackComp T rank d f (h ≫ g) :=
  square_paste (boundedAssembly R T rank d) (sheafPolynomialModelPullback f)
    (sheafPolynomialModelPullback g) (sheafPolynomialModelPullback h)
    (boundedReadingAssembly S T rank d) (boundedReadingAssembly U T rank d) (boundedReading L T rank d)
    (sheafPolynomialModelPullbackComp f g) (sheafPolynomialModelPullbackComp g h)
    (sheafPolynomialModelPullbackComp (g ≫ f) h) (sheafPolynomialModelPullbackComp f (h ≫ g))
    (NativePullback.bounded_assoc rank d f g h)

end ModelTable

end

end SHIGURE.Reconstruction.ProjectiveTests
