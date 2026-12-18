import Formal.SHIGURE.Part5.Transport.RecordRelation

/-!
# 系14.5a　証人付き記録の輸送と忘却

## Implementation notes

記録の証人は図式の標準同型で運ぶ。一般の比較には証人の保存だけを課す。
第11章で二つの射影に対して必要な持ち上げを同じ標準同型から取り出す。
-/

open CategoryTheory
universe u v w z i j r
noncomputable section
namespace SHIGURE.Transport.Exact.Record

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {J : Type i} [Category.{j} J] {W : Witnesses.{_,_,r} (Diagram p J)}

/-- 証人を忘れてから図式の底を取る。 -/
def projection (W : Witnesses.{_,_,r} (Diagram p J)) : W.Elements ⥤ B :=
  W.forget ⋙ Diagram.projection p J

variable (X : W.Elements) {b : B} {e : X.fst.base ≅ b} (F : FiberLift p e)

/-- 証人を全成分の標準射に沿って送る。 -/
def move (X : W.Elements) {e : X.fst.base ≅ b} (F : FiberLift p e) : W.Elements :=
  ⟨X.fst.move F, W.transport (X.fst.standard F) X.snd⟩

/-- 証人を戻す逆射も持つ標準比較。 -/
def standard (X : W.Elements) {e : X.fst.base ≅ b} (F : FiberLift p e) :
    X ≅ move X F where
  hom := ⟨(X.fst.standard F).hom,W.forward _ X.snd⟩
  inv := ⟨(X.fst.standard F).inv,W.backward _ X.snd⟩
  hom_inv_id := Subtype.ext (X.fst.standard F).hom_inv_id
  inv_hom_id := Subtype.ext (X.fst.standard F).inv_hom_id

/-- 証人を忘れると同じ図式の標準射を得る。 -/
theorem forget_standard :
    (W.forget).map (standard X F).hom = (X.fst.standard F).hom := rfl

/-- 記録の標準射は塔の第一射影、第二射影と全射影で強い。 -/
theorem tower :
    Ariadne.Strong (W.forget) (standard X F).hom ∧
    Ariadne.Strong (Diagram.projection p J) ((W.forget).map (standard X F).hom) ∧
    Ariadne.Strong (projection W) (standard X F).hom :=
  ⟨Ariadne.Strong.iso _ (standard X F), Ariadne.Strong.iso _ (X.fst.standard F),
    Ariadne.Strong.iso _ (standard X F)⟩

/-- 証人を含めて比較したときの前合成全単射。 -/
theorem bijective (Z : W.Elements) (v : b ⟶ Z.fst.base) :
    Function.Bijective (Ariadne.precompLift (projection W) (standard X F).hom (Z := Z) v) :=
  (Ariadne.strong_iff (projection W) (standard X F).hom).mp (tower X F).2.2 Z v

/-- 第一射影を通じて強い持ち上げの因子を取っても、直接の因子と一致する。 -/
theorem factor {Z : W.Elements} (h : X ⟶ Z) (v : b ⟶ Z.fst.base)
    (hv : (projection W).map h = e.hom ≫ v) :
    ∃! k : move X F ⟶ Z, (projection W).map k = v ∧ (standard X F).hom ≫ k = h ∧
      k.val = (X.fst.standard F).inv ≫ h.val := by
  obtain ⟨k,⟨hk,hk'⟩,hu⟩ :=
    (tower X F).2.2.factor h v hv
  refine ⟨k,⟨hk,hk',?_⟩,fun l hl => hu l ⟨hl.1,hl.2.1⟩⟩
  rw [← hk']
  change k.val = (X.fst.standard F).inv ≫ (X.fst.standard F).hom ≫ k.val
  rw [Iso.inv_hom_id_assoc]

end SHIGURE.Transport.Exact.Record
