import Formal.SHIGURE.Part5.Transport.MixedUnitSquare

/-!
# 命題14.6c　完全な名前対応の標準座標での比較

## Implementation notes

係数変更の単位は引き戻しても各元に係数 1 を付ける写像である。
この一致で、標準座標での等式が与える同型と木の商に対する混合比較を結ぶ。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q)
    (v : SemanticChanges.TensorTheory.Interpretation Q P)
    (l : i.arrow ≫ v.arrow = 𝟙 P) (r : v.arrow ≫ i.arrow = 𝟙 Q)
    (p : SingleOutput P) (q : SingleOutput Q) {A B : CommAlgCat.{u} k} (b : A ⟶ B)

/-- 引き戻した単位の終域の同定。 -/
theorem unit_target_eq (M : Models Q A) :
    (restriction P b p).obj
          ((coefficientChange P b).obj ((modelPullback i A).obj M)) =
          (modelPullback i A).obj ((restriction Q b q).obj ((coefficientChange Q b).obj M)) :=
          (congrArg (restriction P b p).obj (Functor.congr_obj (model_coefficient_square i b) M)).trans
            (Functor.congr_obj (square i p q b) ((coefficientChange Q b).obj M))

/-- 係数変更の単位は解釈による引き戻しの下で保存される。 -/
theorem pull_unit (M : Models Q A) :
    (modelPullback i A).map ((adjunction Q q b).unit.app M) =
      (adjunction P p b).unit.app ((modelPullback i A).obj M) ≫
        eqToHom (unit_target_eq i p q b M) := by
  apply ObjectProperty.hom_ext
  apply TensorStructure.Hom.ext
  funext s
  apply LinearMap.ext
  intro x
  exact (transport (unit_target_eq i p q b M) s
    (((adjunction P p b).unit.app ((modelPullback i A).obj M)).hom.onSort s x)
    (((modelPullback i A).map ((adjunction Q q b).unit.app M)).hom.onSort s x) HEq.rfl).symm

include l r in
/-- 再添字づけと係数変更との厳密な交換は、右随伴から決まる比較そのものである。 -/
theorem rename_square :
    eqToIso (model_coefficient_square v b) =
      canonical ((renameAdj i v l r A).comp (adjunction Q q b))
        ((adjunction P p b).comp (renameAdj i v l r B)) (square i p q b).symm := by
  exact inverse_square (cancel i v l A) (cancel v i r A) (cancel i v l B) (cancel v i r B)
    (adjunction P p b) (adjunction Q q b) (model_coefficient_square v b)
    (square i p q b) (unit_target_eq i p q b) (pull_unit i p q b)

/-- 標準座標での比較は、木の商の比較を再添字づけで表示したものになる。 -/
theorem reindex_delta :
    Functor.isoWhiskerRight (reindex i v l r A q) (coefficientChange Q b) ≪≫
      eqToIso (model_coefficient_square v b) =
    delta i p q b ≪≫ Functor.isoWhiskerLeft (coefficientChange P b) (reindex i v l r B q) := by
  rw [rename_square i v l r p q b,delta_eq]
  simp only [mixed_eq,reindex_eq_canonical]
  rw [before (adjunction P p b),after _ _ _ (adjunction Q q b),canonical_trans,canonical_trans]

end SHIGURE.Transport.Multilinear.Mixed
