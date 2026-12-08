import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Return an entire rooted chain to its original ambient category -/

universe u v w a b c

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- Reconstruct a whole chain, include it, and use its native unit to compare
it with the original chain. The square fixes every comparison and edge. -/
noncomputable def changeNerveOriginalReadout
    {A : Type u} {B : Type v} {C : Type w} [Category.{a} A] [Category.{b} B] [Category.{c} C]
    (root : A ⥤ B) (into : B ⥤ C) (originalInto : A ⥤ C) (nativeRoot : C ⥤ C)
    (square : root ⋙ into = originalInto ⋙ nativeRoot) (unit : nativeRoot ≅ 𝟭 C)
    {n : ℕ} (original : ChangeNerveGroupoid A n) (read : ChangeNerveGroupoid B n)
    (reconstruction : read ≅ (changeNerveMap root n).obj original) :
    (changeNerveMap into n).obj read ≅ (changeNerveMap originalInto n).obj original :=
  (changeNerveMap into n).mapIso reconstruction ≪≫
    eqToIso (congrArg (fun F : A ⥤ C => (changeNerveMap F n).obj original) square) ≪≫
    (changeNerveMapIso unit n).app ((changeNerveMap originalInto n).obj original)

end SHIGURE.SemanticChanges
