import Formal.SHIGURE.Part5.Geometry.BettiFiber
import Formal.SHIGURE.Part5.Geometry.BettiResidue

/-!
# 補題D.4　局所表示の二つの行列からの次元計算

## Implementation notes

近傍で選んだ三項の基底を使い、切断の行列の各成分の芽を取る。
元のスキームの剰余体を定義の段階で近傍の剰余体と同一視せず、
茎写像の逆を通して基底を移した後、剰余体の写像で階数を比較する。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}}
attribute [local instance] HasDerivedCategory.standard
open scoped SHIGURE.Diagnostic.Input
variable {E : CochainComplex X.Modules ℤ} (h : PseudoCoherent E)

variable {n m l : ℕ}

/-- 補題D.4 の局所代表を剰余体へ移した三項の次元計算。
開埋め込みは近傍、三つの同型は擬連接性の有限自由表示に由来する。 -/
theorem finrank_localModel {Y : Scheme.{u}} (ι : X ⟶ Y) [IsOpenImmersion ι] (y : X)
    (P : CochainComplex X.Modules ℤ)
    (a : P.X 0 ≅ standard X n) (b : P.X 1 ≅ standard X m) (c : P.X 2 ≅ standard X l) :
    Module.finrank (Y.residueField (ι y))
      ((((ModuleCat.extendScalars (Y.residue (ι y)).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (localModel ι y P)).homology 1) =
      value (sectionMatrix a b (P.d 0 1)) (sectionMatrix b c (P.d 1 2)) (X.Γevaluation y).hom := by
  let r := ι.stalkMap y
  refine (finrank_tensor (localModel ι y P) (transportBasis r (stalkBasis y a))
    (transportBasis r (stalkBasis y b)) (transportBasis r (stalkBasis y c))
    (Y.residue (ι y)).hom).trans ?_
  have h₀ := transportBasis_matrix r (stalkBasis y a) (stalkBasis y b)
    ((moduleStalk y).map (P.d 0 1))
  have h₁ := transportBasis_matrix r (stalkBasis y b) (stalkBasis y c)
    ((moduleStalk y).map (P.d 1 2))
  rw [stalkBasis_matrix] at h₀ h₁
  exact (congrArg₂ (fun A B => value A B (Y.residue (ι y)).hom) h₀ h₁).trans
    (value_residue ι y _ _)

/-- 補題D.4 の任意の局所表示での一次 Betti 数。近傍の点に共通の二つの切断の行列を使う。 -/
theorem betti_onOpen (U : X.Opens) (P : CochainComplex U.toScheme.Modules ℤ)
    (d : ℤ) (hd : P.IsStrictlyLE d)
    (hP : ∀ i, ∃ r, Nonempty (P.X i ≅ standard U.toScheme r))
    (e : DerivedCategory.Q.obj (onOpen E U) ≅ DerivedCategory.Q.obj P)
    (a : P.X 0 ≅ standard U.toScheme n) (b : P.X 1 ≅ standard U.toScheme m)
    (c : P.X 2 ≅ standard U.toScheme l) (y : U.toScheme) :
    betti h (U.ι y) =
      value (sectionMatrix a b (P.d 0 1)) (sectionMatrix b c (P.d 1 2))
        (U.toScheme.Γevaluation y).hom := by
  haveI := isKProjective_localModel U.ι y P d hd hP
  exact (betti_eq h _ _ (stalkDerivedIso E U y P e)).trans
    (finrank_localModel U.ι y P a b c)

end SHIGURE.Diagnostic.Betti
