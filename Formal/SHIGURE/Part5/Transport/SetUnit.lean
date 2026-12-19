import Formal.SHIGURE.Part5.Transport.SetAdjunction

/-!
# 構成14.6b　集合値の生成元での計算

## Implementation notes

第2章の理論射の代表による引き戻しについて、生成元への作用と自然性を
取り出す。三角恒等式では商モデルの射の等式を用いる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {S T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (i : Interpretation S T) (eqs : Equations T)

variable [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]

/-- 左随伴の対象は合同関係による商モデル。 -/
theorem left_obj (A : Model S) : (left i eqs).obj A = model i A eqs := rfl

/-- 左随伴は生成元のラベルに元の射を作用させる。 -/
theorem left_map {A A' : Model S} (f : A ⟶ A') (s) (x : A.obj.carrier s) :
    ((left i eqs).map f).hom.onSort (i.onSort s) (image i A s x) =
      image i A' s (f.hom.onSort s x) :=
  lift_image i A (f ≫ unit i A' eqs) eqs s x

/-- 単位は項の生成元の同値類を与える。 -/
theorem unit_apply (A : Model S) (s) (x : A.obj.carrier s) :
    ((adjunction i eqs).unit.app A).hom.onSort s x = image i A s x := rfl

/-- 余単位は生成元のラベルを読む。 -/
theorem counit_apply (B : Model T) (s) (x : B.obj.carrier (i.onSort s)) :
    ((adjunction i eqs).counit.app B).hom.onSort (i.onSort s)
      (image i (i.pullback.obj B) s x) = x :=
  lift_image i _ (B := B) (𝟙 (i.pullback.obj B)) eqs s x

/-- 源のモデルについての自然性。 -/
theorem pre {A A' : Model S} {B : Model T} (f : A ⟶ A') (g : model i A' eqs ⟶ B) :
    hom i eqs A B ((left i eqs).map f ≫ g) = f ≫ hom i eqs A' B g :=
  (adjunction i eqs).homEquiv_naturality_left f g

/-- 構成14.6b の集合値の場合の両三角恒等式。 -/
theorem triangles (A : Model S) (B : Model T) :
    let L := left i eqs
    let U := i.pullback
    let h := adjunction i eqs
    L.map (h.unit.app A) ≫ h.counit.app (L.obj A) = 𝟙 _ ∧
      h.unit.app (U.obj B) ≫ U.map (h.counit.app B) = 𝟙 _ :=
  ⟨(adjunction i eqs).left_triangle_components A,
    (adjunction i eqs).right_triangle_components B⟩

end SHIGURE.Transport.Equational
