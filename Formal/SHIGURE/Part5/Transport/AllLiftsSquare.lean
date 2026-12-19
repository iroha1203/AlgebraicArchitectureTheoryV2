import Formal.SHIGURE.Part5.Transport.AllLifts

/-!
# 第15章 §15.5　指定同型と比較の端点表示

## Implementation notes

矢印圏の同型に二つの評価関手を適用する。比較条件を各端点で判定できることは射の外延性による。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Lifting

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D] {F : C ⥤ D}
  {δ : Arrow D} (x y : AllLifts F δ)

/-- §15.5 の指定同型をなす端点の二同型は、変更の像と指定変更との間で可換。 -/
theorem endpoint_square :
    (Arrow.leftFunc.mapIso x.iso.hom.iso).hom ≫ δ.hom =
      F.map x.fst.of.hom ≫ (Arrow.rightFunc.mapIso x.iso.hom.iso).hom :=
  Arrow.w x.iso.hom.iso.hom

/-- §15.5 の core 間の関手の作用。比較同型の両成分を元の関手で送る。 -/
theorem endpoint_image (ζ : x.fst.of ≅ y.fst.of) :
    (F.mapArrow.mapIso ζ).hom.left = F.map ζ.hom.left ∧
    (F.mapArrow.mapIso ζ).hom.right = F.map ζ.hom.right := ⟨rfl, rfl⟩

/-- §15.5 の比較に必要な指定同型の保存は、端点ごとの二つの等式と同値。 -/
theorem endpoint_condition_iff (ζ : x.fst.of ≅ y.fst.of) :
    F.mapArrow.mapIso ζ ≪≫ y.iso.hom.iso = x.iso.hom.iso ↔
    F.map ζ.hom.left ≫ y.iso.hom.iso.hom.left = x.iso.hom.iso.hom.left ∧
    F.map ζ.hom.right ≫ y.iso.hom.iso.hom.right = x.iso.hom.iso.hom.right := by
  constructor
  · intro e
    exact ⟨congrArg (fun t => t.hom.left) e, congrArg (fun t => t.hom.right) e⟩
  · exact fun h => Iso.ext (Arrow.hom_ext _ _ h.1 h.2)

end SHIGURE.Transport.Lifting
