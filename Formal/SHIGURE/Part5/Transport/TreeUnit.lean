import Formal.SHIGURE.Part5.Transport.TreeAdjunction

/-!
# 構成14.6b　生成元上の作用

## Implementation notes

随伴の抽象的な自然性と三角恒等式を、第7章の構造射の等式として取り出す。
射と余単位の作用は延長の生成元における計算則で決定する。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Relative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P Q : SemanticChanges.TensorTheory.Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q) (single : SingleOutput Q)

/-- 左随伴の対象は構成14.6b の商モデル。 -/
theorem left_obj (A : Models P R) : (left i single R).obj A = model i A single := rfl

/-- 構成した随伴の単位は生成元の剰余類を与える。 -/
theorem unit_apply (A : Models P R) (s) (x : A.obj.carrier s) :
    ((adjunction i single R).unit.app A).hom.onSort s x = image i A s x := rfl

/-- 射は生成元のラベルに元の射を作用させる。 -/
theorem left_map {A A' : Models P R} (f : A ⟶ A') (s) (x : A.obj.carrier s) :
    ((left i single R).map f).hom.onSort (i.onSort s) (image i A s x) =
      image i A' s (f.hom.onSort s x) :=
  lift_image i A (f ≫ unit i A' single) single s x

/-- 余単位は生成元のラベルを取り出す。 -/
theorem counit_apply (B : Models Q R) (s) (x : B.obj.carrier (i.onSort s)) :
    ((adjunction i single R).counit.app B).hom.onSort (i.onSort s)
      (image i ((modelPullback i R).obj B) s x) = x :=
  lift_image i _ (B := B) (𝟙 ((modelPullback i R).obj B)) single s x

/-- 源のモデルにおける自然性。 -/
theorem pre {A A' : Models P R} {B : Models Q R} (f : A ⟶ A') (g : model i A' single ⟶ B) :
    hom i single A B ((left i single R).map f ≫ g) = f ≫ hom i single A' B g :=
  (adjunction i single R).homEquiv_naturality_left f g

/-- 構成14.6b の両三角恒等式。 -/
theorem triangles (A : Models P R) (B : Models Q R) :
    let L := left i single R
    let U := modelPullback i R
    let h := adjunction i single R
    L.map (h.unit.app A) ≫ h.counit.app (L.obj A) = 𝟙 _ ∧
      h.unit.app (U.obj B) ≫ U.map (h.counit.app B) = 𝟙 _ :=
  ⟨(adjunction i single R).left_triangle_components A,
    (adjunction i single R).right_triangle_components B⟩

end SHIGURE.Transport.Multilinear.Relative
