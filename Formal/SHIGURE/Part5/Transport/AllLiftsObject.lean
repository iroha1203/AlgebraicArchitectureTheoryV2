import Formal.SHIGURE.Part5.Transport.AllLifts

/-!
# 第15章 §15.5　全持ち上げの対象の記述

## Implementation notes

構成8.8 の 2-ファイバーから、終対象側の一意な成分を除き、core の同型を矢印圏の
同型に戻す。指定同型の存在だけを記録すると比較射の条件に必要な同型を取り出せないため、
本文の対を依存和で表す。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges

universe u v w z

noncomputable section
namespace SHIGURE.Transport.Lifting

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D] (F : C ⥤ D)
  (δ : Arrow D)

/-- §15.5 の関手と指定射に対する `liftArrow` の復元公式。
任意の持ち上げから変更と指定同型を読み戻し、再構成した対象を元の対象に簡約する。 -/
@[simp] theorem liftArrow_eta (x : AllLifts F δ) :
    liftArrow F δ x.fst.of x.iso.hom.iso = x := by
  obtain ⟨h, ⟨⟨⟩⟩, θ⟩ := x
  exact congrArg (endpointFiberObj (mapChanges F) (Core.mk δ) h) (Iso.ext rfl)

/-- §15.5 の対象の記述。二つの圏の間の関手と像側の指定射だけを固定し、
任意の変更とその像の指定同型の対を全持ち上げの対象と同定する。
順写像は対の取り出し、逆写像は `liftArrow` に簡約する。 -/
@[simps apply symm_apply]
def allLiftsObjEquiv : AllLifts F δ ≃ Σ h : Arrow C, F.mapArrow.obj h ≅ δ where
  toFun x := ⟨x.fst.of, x.iso.hom.iso⟩
  invFun p := liftArrow F δ p.1 p.2
  left_inv := liftArrow_eta F δ
  right_inv _ := rfl

end SHIGURE.Transport.Lifting
