import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Coefficient compatibility on complete chains (Theorem 7.7)

Postcomposition acts at every vertex. The two equations for natural
transformations use the same comparisons as the input categories.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges

/-- Theorem 7.7. Read a comparison of Construction 7.5 on chains with the
two successive functors visible at each endpoint. -/
def contextNerveSquare {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {P : A ⥤ B} {Q : C ⥤ D} {F : A ⥤ C} {G : B ⥤ D} (k : P ⋙ G ≅ F ⋙ Q) (n : ℕ) :
    changeNerveMap P n ⋙ changeNerveMap G n ≅ changeNerveMap F n ⋙ changeNerveMap Q n :=
  changeNerveMapIso k n

/-- Theorem 7.7. Read the unit on chains with the identity as its target. -/
def contextNerveUnit {A : Type*} [Category* A] {F : A ⥤ A} (u : F ≅ 𝟭 A) (n : ℕ) :
    changeNerveMap F n ≅ 𝟭 _ :=
  changeNerveMapIso u n

/-- Theorem 7.7. Read the compositor on chains with its two separate
coefficient actions as source. -/
def contextNerveTower {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {G : B ⥤ C} {K : A ⥤ C} (t : F ⋙ G ≅ K) (n : ℕ) :
    changeNerveMap F n ⋙ changeNerveMap G n ≅ changeNerveMap K n :=
  changeNerveMapIso t n

/-- Theorem 7.7. A restriction satisfying the unit law of Theorem 7.6
induces a restriction with the same law on every level of the change nerve. -/
theorem ContextUnitLaw.nerve {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {F : A ⥤ A} {G : B ⥤ B} {k : L ⋙ G ≅ F ⋙ L}
    {X : F ≅ 𝟭 A} {Y : G ≅ 𝟭 B} (law : ContextUnitLaw L k X Y) (n : ℕ) :
    ContextUnitLaw (changeNerveMap L n) (F := changeNerveMap F n) (G := changeNerveMap G n)
      (contextNerveSquare k n) (contextNerveUnit X n) (contextNerveUnit Y n) := by
  intro M
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  exact law (M.of.obj i)

/-- Theorem 7.7. The three restriction comparisons on chains preserve
the complete coefficient compositor by the equation of Theorem 7.6. -/
theorem ContextTowerLaw.nerve {A B C D E H : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* H]
    {P : A ⥤ B} {Q : C ⥤ D} {R : E ⥤ H}
    {F : A ⥤ C} {G : C ⥤ E} {K : A ⥤ E}
    {F' : B ⥤ D} {G' : D ⥤ H} {K' : B ⥤ H}
    {a : P ⋙ F' ≅ F ⋙ Q} {b : Q ⋙ G' ≅ G ⋙ R} {c : P ⋙ K' ≅ K ⋙ R}
    {x : F ⋙ G ≅ K} {y : F' ⋙ G' ≅ K'} (law : ContextTowerLaw P Q R a b c x y) (n : ℕ) :
    ContextTowerLaw (changeNerveMap P n) (changeNerveMap Q n) (changeNerveMap R n)
      (F := changeNerveMap F n) (G := changeNerveMap G n) (K := changeNerveMap K n)
      (F' := changeNerveMap F' n) (G' := changeNerveMap G' n) (K' := changeNerveMap K' n)
      (contextNerveSquare a n) (contextNerveSquare b n) (contextNerveSquare c n)
      (contextNerveTower x n) (contextNerveTower y n) := by
  intro M
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  exact law (M.of.obj i)

end SHIGURE.PolynomialRealizations.FixedShared
