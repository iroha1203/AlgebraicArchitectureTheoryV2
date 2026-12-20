import Formal.SHIGURE.Part5.Spectral.SpectrumChartPoint

/-!
# 定理D.8　係数写像を指定した茎の基底変更

## Implementation notes

大域切断の係数写像は合成射から直接作るので、係数の合成を定義展開で比較すると
根代数の依存型まで追うことになる。ここではアフィンスキームへの射の等式を
環射の等式に戻し、任意の二つの係数表示を比較する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A A' Ω : Type u} [CommRing A] [CommRing A'] [Field Ω]
  {B B' : Scheme.{u}} {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')}
  {P : A[X]} {P' : A'[X]} (b : A →+* A') (g : B' ⟶ B)
  (w : t' ≫ Spec.map (ofHom b) = g ≫ t) (m : P.map b = P')
  (x : Spec (.of Ω) ⟶ B') {c : A' →+* Ω} (hc : Spec.map (ofHom c) = x ≫ t')


variable [IsAlgClosed Ω] (Λ : Type u) [Ring Λ]
attribute [local instance] hasSheafifyModule

/-- 定理D.8 の基底変更で各茎を移す写像。補題D.6 の標準比較射を各点で読む。 -/
def transfer :
    stalk (x ≫ g) (direct (display t P) Λ).val ⟶ stalk x (direct (display t' P') Λ).val :=
  (inverseFiberIso g x).hom.app (direct (display t P) Λ) ≫
    (SmallEtale.point x).sheafFiber.map (SmallEtale.compare (transition_isPullback b g w m) Λ)

/-- 定理D.8 の各根の評価。幾何点を与える二つの係数写像は同じ基底変更を表し、
モニック性と根の一致を用いて標準比較の前後を照合する。 -/
theorem transfer_apply {d : A →+* Ω} (hd : Spec.map (ofHom d) = (x ≫ g) ≫ t)
    (hP : P.Monic) (hP' : P'.Monic) (s : stalk (x ≫ g) (direct (display t P) Λ).val)
    (a : values P d) (a' : values P' c) (ha : a.val = a'.val) :
    rootStalk (square t' P') x hc hP' Λ (transfer b g w m x Λ s) a' =
      rootStalk (square t P) (x ≫ g) hd hP Λ s a := by
  have he : d = c.comp b := by
    exact congrArg CommRingCat.Hom.hom
      (Spec.map_injective (hd.trans (spec_comp_transition b g w x hc).symm))
  subst d
  exact rootStalk_transition b g w m x hc hP Λ s a a' ha

/-- 定理D.8 の評価を根集合と一致する二つの集合の間で比較する。
集合の一致には固有値集合と特性多項式の根集合の一致を代入する。 -/
theorem transfer_values {d : A →+* Ω} (hd : Spec.map (ofHom d) = (x ≫ g) ≫ t)
    (hP : P.Monic) (hP' : P'.Monic) (s : stalk (x ≫ g) (direct (display t P) Λ).val)
    {I J : Set Ω} (hi : values P d = I) (hj : values P' c = J) (e : J = I) (μ : J) :
    rootStalk (square t' P') x hc hP' Λ (transfer b g w m x Λ s)
      (Set.inclusion hj.symm.subset μ) =
    rootStalk (square t P) (x ≫ g) hd hP Λ s
      (Set.inclusion hi.symm.subset (Set.inclusion e.subset μ)) :=
  transfer_apply b g w m x hc Λ hd hP hP' s _ _ rfl

end SHIGURE.Diagnostic.RootFamily
