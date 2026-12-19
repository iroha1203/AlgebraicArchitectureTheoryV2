import Formal.SHIGURE.Part5.Transport.SetLift

/-!
# 構成14.6b　集合値の等式理論に沿う左随伴

## Implementation notes

第1章の解釈そのものから第2章のモデルの引き戻しへの随伴を作る。
合同関係で割った項からの射は生成元で決まり、標準射との合成は後合成に関し自然である。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {S T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (i : Interpretation S T) (eqs : Equations T)

/-- 商モデルの射は全ての生成元での値で決まる。 -/
theorem hom_ext {A : Model S} {B : Model T} {f g : model i A eqs ⟶ B}
    (e : ∀ s x, f.hom.onSort (i.onSort s) (image i A s x) =
      g.hom.onSort (i.onSort s) (image i A s x)) : f = g := by
  apply ObjectProperty.hom_ext
  apply project_ext (closed i A)
  apply free_ext
  rintro t ⟨⟨s,rfl⟩,x⟩
  exact e s x

variable [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]

/-- 構成14.6b の集合値モデルの射の全単射。 -/
def hom (A : Model S) (B : Model T) :
    (model i A eqs ⟶ B) ≃ (A ⟶ i.pullback.obj B) where
  toFun f := unit i A eqs ≫ i.pullback.map f
  invFun h := lift i A h eqs
  left_inv f := hom_ext i eqs (fun s x =>
    lift_image i A (unit i A eqs ≫ i.pullback.map f) eqs s x)
  right_inv h := Model.hom_ext (lift_image i A h eqs)

/-- 目標モデルについての自然性。 -/
theorem post (A : Model S) (B C : Model T) (g : B ⟶ C) (f : model i A eqs ⟶ B) :
    hom i eqs A C (f ≫ g) = hom i eqs A B f ≫ i.pullback.map g := rfl

/-- 集合値の解釈に沿う生成元と関係の関手。 -/
def left : Model S ⥤ Model T :=
  Adjunction.leftAdjointOfEquiv (F_obj := fun A => model i A eqs)
    (G := i.pullback) (hom i eqs) (post i eqs)

/-- 構成14.6b の集合値の場合。第2章の理論射に沿う引き戻しの左随伴。 -/
def adjunction : left i eqs ⊣ Theory.modelPullback (Theory.ofInterpretation i) :=
  Adjunction.adjunctionOfEquivLeft (F_obj := fun A => model i A eqs)
    (G := i.pullback) (hom i eqs) (post i eqs)

include eqs in
/-- 任意の同値類として与えた理論射の引き戻しにも左随伴が存在する。 -/
theorem has_left (f : S ⟶ T) : (Theory.modelPullback f).IsRightAdjoint := by
  induction f using Quotient.inductionOn with
  | _ j => exact ⟨left j eqs, ⟨adjunction j eqs⟩⟩

end SHIGURE.Transport.Equational
