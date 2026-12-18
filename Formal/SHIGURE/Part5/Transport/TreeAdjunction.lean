import Formal.SHIGURE.Part5.Transport.TreeLift

/-!
# 構成14.6b　解釈に沿う左随伴

## Implementation notes

商からの射の一致を自由構造へ戻し、葉の上で検査する。生成元の剰余類との
合成と評価による延長が互いに逆なので、目標モデルについて自然な全単射から
左随伴の射に対する作用が決まる。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Relative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P Q : SemanticChanges.TensorTheory.Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q) (single : SingleOutput Q)

/-- 商モデルからの射は全ての生成元での値で決まる。 -/
theorem hom_ext {A : Models P R} {B : Models Q R} {f g : model i A single ⟶ B}
    (e : ∀ s x, f.hom.onSort (i.onSort s) (image i A s x) =
      g.hom.onSort (i.onSort s) (image i A s x)) : f = g := by
  apply ObjectProperty.hom_ext
  apply project_ext (closed i A)
  apply Tree.hom_ext
  rintro t ⟨⟨s,rfl⟩,x⟩
  exact e s x

/-- 構成14.6b の標準射による全単射。 -/
def hom (A : Models P R) (B : Models Q R) :
    (model i A single ⟶ B) ≃ (A ⟶ (modelPullback i R).obj B) where
  toFun f := unit i A single ≫ (modelPullback i R).map f
  invFun h := lift i A h single
  left_inv f := hom_ext i single (fun s x =>
    lift_image i A (unit i A single ≫ (modelPullback i R).map f) single s x)
  right_inv h := by
    apply ObjectProperty.hom_ext
    apply TensorStructure.Hom.ext
    funext s
    exact LinearMap.ext (lift_image i A h single s)

/-- 目標モデルにおける自然性。 -/
theorem post (A : Models P R) (B C : Models Q R) (g : B ⟶ C) (f : model i A single ⟶ B) :
    hom i single A C (f ≫ g) = hom i single A B f ≫ (modelPullback i R).map g := rfl

variable (R : Type u) [CommRing R] [Algebra k R]

/-- 解釈に沿って生成元と関係から構成する関手。 -/
def left : Models P R ⥤ Models Q R :=
  Adjunction.leftAdjointOfEquiv (F_obj := fun A => model i A single)
    (G := modelPullback i R) (hom i single) (post i single)

/-- 構成14.6b。解釈に沿う引き戻しの左随伴。 -/
def adjunction : left i single R ⊣ modelPullback i R :=
  Adjunction.adjunctionOfEquivLeft (F_obj := fun A => model i A single)
    (G := modelPullback i R) (hom i single) (post i single)

end SHIGURE.Transport.Multilinear.Relative
