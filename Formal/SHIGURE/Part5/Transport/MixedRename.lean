import Formal.SHIGURE.Part5.Transport.MixedDelta
import Formal.SHIGURE.Part5.Transport.MixedWhisker

/-!
# 命題14.6c　完全な名前対応と再添字づけ

## Implementation notes

まず引き戻しが両側逆になることを、第7章の射の等式から示す。
この形なら、構成14.4 の許可された完全な名前対応をそのまま適用できる。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

/-- 厳密な逆関手に対する随伴。単位と余単位は等式の輸送。 -/
def inverseAdjunction {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (l : F ⋙ G = 𝟭 C) (r : G ⋙ F = 𝟭 D) : F ⊣ G :=
  Adjunction.mkOfUnitCounit {
    unit := eqToHom l.symm
    counit := eqToHom r
    left_triangle := by
      ext X
      simp [eqToHom_map]
    right_triangle := by
      ext X
      simp [eqToHom_map] }

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q)
    (v : SemanticChanges.TensorTheory.Interpretation Q P)
    (l : i.arrow ≫ v.arrow = 𝟙 P) (r : v.arrow ≫ i.arrow = 𝟙 Q)
    (A : CommAlgCat.{u} k)

include l in
/-- 逆方向の翻訳を続けた引き戻し。 -/
theorem cancel :
    modelPullback v A ⋙ modelPullback i A = 𝟭 _ :=
  (modelPullback_comp i v A).trans ((modelPullback_eq (v.comp i)
    (SemanticChanges.TensorTheory.Interpretation.identity P) (Quotient.exact l) A).trans
    (modelPullback_identity P A))

/-- 再添字づけを左随伴として用いる。 -/
def renameAdj : modelPullback v A ⊣ modelPullback i A :=
  inverseAdjunction (cancel i v l A) (cancel v i r A)

/-- 完全な名前対応では木の商による左随伴は逆向きの引き戻しに自然同型。 -/
def reindex (q : SingleOutput Q) : Relative.left i q A ≅ modelPullback v A :=
  canonical (Relative.adjunction i q A) (renameAdj i v l r A) rfl

/-- 再添字づけを逆関手による随伴の比較として計算する。 -/
theorem reindex_eq_canonical (q : SingleOutput Q) : reindex i v l r A q =
    canonical (Relative.adjunction i q A) (renameAdj i v l r A) rfl := rfl

end SHIGURE.Transport.Multilinear.Mixed
