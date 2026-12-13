import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegalTransport
import Mathlib.CategoryTheory.Whiskering

/-! # Coherent comparison of evaluated transports

A comparison between two evaluated routes has a unique lift to the original
routes when their common evaluation functor is fully faithful. The defining
pasting equation identifies the lift using the given evaluation squares.
The same squares also compare Segal splitting and its inverse through the
original evaluation equivalences, including their units and counits.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport
open CategoryTheory

variable {X Y Z A B C : Type*}
  [Category* X] [Category* Y] [Category* Z] [Category* A] [Category* B] [Category* C]

/-- Theorem 7.7 coherence helper. The two functor unitors compare evaluation before and after an
identity transport for any evaluation functor. -/
def unit (E : X ⥤ A) : 𝟭 X ⋙ E ≅ E ⋙ 𝟭 A :=
  Functor.leftUnitor E ≪≫ (Functor.rightUnitor E).symm

/-- Paste two original evaluation squares without changing either transport. -/
def paste {E₀ : X ⥤ A} {E₁ : Y ⥤ B} {E₂ : Z ⥤ C}
    {L : X ⥤ Y} {R : Y ⥤ Z} {M : A ⥤ B} {N : B ⥤ C}
    (first : L ⋙ E₁ ≅ E₀ ⋙ M) (second : R ⋙ E₂ ≅ E₁ ⋙ N) :
    (L ⋙ R) ⋙ E₂ ≅ E₀ ⋙ (M ⋙ N) :=
  Functor.associator L R E₂ ≪≫
    Functor.isoWhiskerLeft L second ≪≫
    (Functor.associator L E₁ N).symm ≪≫
    Functor.isoWhiskerRight first N ≪≫
    Functor.associator E₀ M N

section Lift
variable {E₀ : X ⥤ A} {E₁ : Y ⥤ B}
  {L R : X ⥤ Y} {M N : A ⥤ B}
  (faithful : E₁.FullyFaithful)
  (left : L ⋙ E₁ ≅ E₀ ⋙ M) (right : R ⋙ E₁ ≅ E₀ ⋙ N) (semantic : M ≅ N)

/-- Lift the actual semantic comparison between two original routes. -/
def lift : L ≅ R :=
  (faithful.whiskeringRight X).preimageIso
    (left ≪≫ Functor.isoWhiskerLeft E₀ semantic ≪≫ right.symm)

/-- Evaluating the comparison and then the right route is exactly the original left evaluation followed by the semantic comparison. -/
theorem lift_paste :
    Functor.isoWhiskerRight (lift faithful left right semantic) E₁ ≪≫ right =
      left ≪≫ Functor.isoWhiskerLeft E₀ semantic := by
  apply Iso.ext
  have read :
      Functor.whiskerRight (lift faithful left right semantic).hom E₁ =
        (left ≪≫ Functor.isoWhiskerLeft E₀ semantic ≪≫ right.symm).hom :=
    (faithful.whiskeringRight X).map_preimage _
  change Functor.whiskerRight (lift faithful left right semantic).hom E₁ ≫ right.hom =
    (left ≪≫ Functor.isoWhiskerLeft E₀ semantic).hom
  rw [read]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- An isomorphism between the original routes is determined by its pasted evaluation. -/
theorem lift_unique (candidate : L ≅ R)
    (evaluated : Functor.isoWhiskerRight candidate E₁ ≪≫ right =
      left ≪≫ Functor.isoWhiskerLeft E₀ semantic) :
    candidate = lift faithful left right semantic := by
  apply Iso.ext
  apply (faithful.whiskeringRight X).map_injective
  have same := congrArg Iso.hom (evaluated.trans (lift_paste faithful left right semantic).symm)
  exact (cancel_mono right.hom).mp same

end Lift
end SHIGURE.SemanticChanges.EvaluatedTransport

namespace SHIGURE.SemanticChanges
open CategoryTheory

variable {X Y C D : Type*} [Category* X] [Category* Y] [Category* C] [Category* D]

/-- Compare two inverse equivalences using the actual forward comparison and the original unit and counit. -/
def inverseEvaluationNaturality {A B : Type*} [Category* A] [Category* B]
    (E : X ≌ A) (E' : Y ≌ B) {L : X ⥤ Y} {M : A ⥤ B}
    (square : L ⋙ E'.functor ≅ E.functor ⋙ M) :
    E.inverse ⋙ L ≅ M ⋙ E'.inverse := by
  calc
    _ ≅ (E.inverse ⋙ L) ⋙ (E'.functor ⋙ E'.inverse) :=
      (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ E'.unitIso
    _ ≅ E.inverse ⋙ ((L ⋙ E'.functor) ⋙ E'.inverse) := Iso.refl _
    _ ≅ E.inverse ⋙ ((E.functor ⋙ M) ⋙ E'.inverse) :=
      Functor.isoWhiskerLeft E.inverse (Functor.isoWhiskerRight square E'.inverse)
    _ ≅ (E.inverse ⋙ E.functor) ⋙ (M ⋙ E'.inverse) := Iso.refl _
    _ ≅ _ := Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _

/-- Evaluating the original raw paths and splitting their actual Segal factors gives an equivalence. -/
def evaluatedPathSegal (n : ℕ) (E : X ≌ ChangeNerveGroupoid C (n + 2)) :
    X ≌ ChangeNervePair C n :=
  E.trans (changeNerveSegalStep C n)

/-- Paste raw path evaluation with the specified transport of the actual Segal factors. -/
def evaluatedPathSegalNaturalityOf (n : ℕ)
    (E : X ≌ ChangeNerveGroupoid C (n + 2)) (E' : Y ≌ ChangeNerveGroupoid D (n + 2))
    (L : X ⥤ Y) (M : ChangeNerveGroupoid C (n + 2) ⥤ ChangeNerveGroupoid D (n + 2))
    (P : ChangeNervePair C n ⥤ ChangeNervePair D n)
    (square : L ⋙ E'.functor ≅ E.functor ⋙ M)
    (segal : M ⋙ (changeNerveSegalStep D n).functor ≅ (changeNerveSegalStep C n).functor ⋙ P) :
    L ⋙ (evaluatedPathSegal n E').functor ≅ (evaluatedPathSegal n E).functor ⋙ P :=
  (Functor.associator L E'.functor (changeNerveSegalStep D n).functor).symm ≪≫
    Functor.isoWhiskerRight square (changeNerveSegalStep D n).functor ≪≫
    Functor.associator E.functor M (changeNerveSegalStep D n).functor ≪≫
    Functor.isoWhiskerLeft E.functor segal ≪≫
    (Functor.associator E.functor (changeNerveSegalStep C n).functor P).symm

/-- The forward raw Segal square uses the complete transported gluing. -/
def evaluatedPathSegalNaturality (n : ℕ) (F : C ⥤ D)
    (E : X ≌ ChangeNerveGroupoid C (n + 2)) (E' : Y ≌ ChangeNerveGroupoid D (n + 2))
    (L : X ⥤ Y) (square : L ⋙ E'.functor ≅ E.functor ⋙ changeNerveMap F (n + 2)) :
    L ⋙ (evaluatedPathSegal n E').functor ≅
      (evaluatedPathSegal n E).functor ⋙ changeNervePairMap F n :=
  evaluatedPathSegalNaturalityOf n E E' L (changeNerveMap F (n + 2))
    (changeNervePairMap F n) square (changeNerveSegalStep_naturality F n)

/-- The inverse Segal square uses the same evaluation pasting and its original units and counits. -/
def evaluatedPathSegalInverseNaturality (n : ℕ) (F : C ⥤ D)
    (E : X ≌ ChangeNerveGroupoid C (n + 2)) (E' : Y ≌ ChangeNerveGroupoid D (n + 2))
    (L : X ⥤ Y) (square : L ⋙ E'.functor ≅ E.functor ⋙ changeNerveMap F (n + 2)) :
    (evaluatedPathSegal n E).inverse ⋙ L ≅
      changeNervePairMap F n ⋙ (evaluatedPathSegal n E').inverse :=
  inverseEvaluationNaturality (evaluatedPathSegal n E) (evaluatedPathSegal n E')
    (evaluatedPathSegalNaturality n F E E' L square)

end SHIGURE.SemanticChanges
