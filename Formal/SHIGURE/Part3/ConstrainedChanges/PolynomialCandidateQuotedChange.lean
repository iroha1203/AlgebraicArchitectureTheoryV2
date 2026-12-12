import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedRestoration

/-! # Change of data by normalizing and quoting on the target

## Implementation notes

Coefficient changes and context restrictions can use the same
operation. Its evaluation square comes from the equality on
objects of the target's prescribed restoration.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (F : A ⥤ B) (Q : B ⥤ D) (N : D ⥤ B)

/-- Theorem 8.6. Reuse the actual comparison functor on arrays,
then generate the chosen finite expressions on the new charts. -/
def quotedChange : A ⥤ D := F ⋙ Q

/-- Theorem 8.6. The normal form of the re-quoted comparison
is naturally identified with the given operation on arrays. -/
def quotedChangeIso (h : Q ⋙ N ≅ 𝟭 B) : quotedChange F Q ⋙ N ≅ F :=
  Functor.isoWhiskerLeft F h ≪≫ F.rightUnitor

/-- Theorem 8.6. Compose the normal form square and the given
comparison with independent evaluation. This is common to both
kinds of change in Definition 8.5. -/
def quotedChangeSquare (h : Q ⋙ N ≅ 𝟭 B) {C : Type*} [Category* C]
    (V : B ⥤ C) (W : A ⥤ C) (e : F ⋙ V ≅ W) :
    quotedChange F Q ⋙ N ⋙ V ≅ W :=
  Functor.isoWhiskerRight (quotedChangeIso F Q N h) V ≪≫ e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
