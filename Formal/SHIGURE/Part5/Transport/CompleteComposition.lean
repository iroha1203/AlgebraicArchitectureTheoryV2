import Formal.SHIGURE.Part5.Transport.CompleteMeaning
import Formal.SHIGURE.Part5.Transport.CompositionInsert
import Formal.SHIGURE.Part5.Transport.CompositionAdmitted

/-!
# 系14.10a　合成の同定と証人

## Implementation notes

元の両端を共有する必要のない一対の記録で合成を計算する。
設定14.9 の比較を座標から作ると、二つの証人を運ぶ順序は変わらない。
標準比較を挿入しても中間同定の像は同じである。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
open SHIGURE.Transport.Composition

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {B : Type i'} [Category.{k'} B]
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A) (F : A ⥤ B)

/-- 二段階の読み取りと記録合成の交換同型。 -/
def compositionIso :
    let L := (C.reading H Q hQ).admitted
    let κ := C.square H Q hQ Φ F
    multiply Φ ⋙ joinedMap L F κ ≅ both L F κ ⋙ multiply (C.meaning H Q hQ Φ F) :=
  admittedIso (C.reading H Q hQ) F (C.square H Q hQ Φ F)

/-- 第一と第二の記録の証人は同じ型対応でそれぞれ運ばれる。 -/
theorem composition_witnesses (x : Pair Φ) :
    let L := (C.reading H Q hQ).admitted
    let κ := C.square H Q hQ Φ F
    Composition.witnesses (C.rules H Q hQ) ((multiply Φ ⋙ joinedMap L F κ).obj x) =
      (Witness.pair W W).map C.forward (Composition.witnesses H ((multiply Φ).obj x)) :=
  witnesses_after (C.reading H Q hQ) F (C.square H Q hQ Φ F) _

/-- 両端の比較を挿入した経路での中間同定の成分。 -/
def middleMap {G : A ⥤ B} (δ : F ≅ G) (x : Pair Φ) :
    ((C.meaning H Q hQ Φ F).obj ((C.reading H Q hQ).admitted.obj x.fst)).of.right ⟶
      ((C.meaning H Q hQ Φ F).obj ((C.reading H Q hQ).admitted.obj x.snd)).of.left :=
  ((both (C.reading H Q hQ).admitted G
    (Composition.insert _ F (C.square H Q hQ Φ F) δ)).obj x).iso.hom.iso.hom

/-- 二経路間の標準比較は中間同定の輸送と整合する。 -/
theorem middle {G : A ⥤ B} (δ : F ≅ G) (x : Pair Φ) :
    let L := (C.reading H Q hQ).admitted
    let κ := C.square H Q hQ Φ F
    ((both L G (Composition.insert L F κ δ)).obj x).iso.hom.iso.hom =
      ((both L F κ).obj x).iso.hom.iso.hom :=
  insert_glue _ _ _ δ x

/-- 経路の選び方によらず中間同定は一意に定まる。 -/
theorem middle_map {G : A ⥤ B} (δ : F ≅ G) (x : Pair Φ) :
    C.middleMap H Q hQ Φ F δ x = C.middleMap H Q hQ Φ F (Iso.refl F) x :=
  (C.middle H Q hQ Φ F δ x).trans (C.middle H Q hQ Φ F (Iso.refl F) x).symm

end Coordinates
end SHIGURE.Transport.Solution.Complete
