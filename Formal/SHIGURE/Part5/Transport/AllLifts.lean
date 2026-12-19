import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Formal.SHIGURE.Part5.Transport.MarkedSquare

/-!
# 第15章 §15.5　指定された変更の全持ち上げ

## Implementation notes

構成7.4 の mapChanges を構成8.8 の端点ファイバーに渡す。変更の可逆性は仮定せず、指定された同型をデータとして残す。
-/

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Lifting

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D] (F : C ⥤ D)
  (δ : Arrow D)

/-- §15.5 の全持ち上げ。構成7.4 の矢印圏の core の間の関手の 2-ファイバー。 -/
abbrev AllLifts := EndpointFiber (mapChanges F) (Core.mk δ)

/-- §15.5 の変更とその像から指定変更への同型が定める持ち上げ。 -/
def liftArrow (h : Arrow C) (θ : F.mapArrow.obj h ≅ δ) : AllLifts F δ :=
  endpointFiberObj _ _ ⟨h⟩ (Core.isoMk θ)

/-- §15.5 の持ち上げの射影を元の変更に簡約する。 -/
@[simp] theorem liftArrow_fst (h : Arrow C) (θ : F.mapArrow.obj h ≅ δ) :
    (liftArrow F δ h θ).fst.of = h := rfl

/-- §15.5 の持ち上げの指定同型を入力の同型に簡約する。 -/
@[simp] theorem liftArrow_iso (h : Arrow C) (θ : F.mapArrow.obj h ≅ δ) :
    (liftArrow F δ h θ).iso.hom.iso = θ := rfl

end SHIGURE.Transport.Lifting
