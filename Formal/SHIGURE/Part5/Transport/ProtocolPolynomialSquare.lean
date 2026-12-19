import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialNeg
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialQuadraticExamples

/-!
# 構成14.10b　二乗と線形な状態写像の区別

## Implementation notes

整数のスペクトル上の同じ直線で、係数 1 の二乗と負の恒等を用いる。
二乗は次数二の原始操作だが、負元の保存に失敗する。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}

namespace Test
open SheafPolynomialQuadraticExamples

/-- 第7章の実例で使われた整数上の直線。 -/
def axis : Carrier base := ⟨line,line_finiteLocallyFree⟩

/-- 二乗を許す操作。 -/
def power : axis ⟶ axis := square

/-- 実際の二乗係数は所定の次数以下。 -/
theorem two : HasSheafDegreeLE axis.obj axis.obj 2 power := square_hasDegreeLE_two

/-- 同じ操作は一次以下にはならない。 -/
theorem not_one : ¬ HasSheafDegreeLE axis.obj axis.obj 1 power := square_not_hasDegreeLE_one

/-- 負の恒等は線形な状態写像の一例。 -/
def minus : axis ⟶ axis := Carrier.linear (-𝟙 line)

/-- 各テストで実際に負元を取る。 -/
theorem minus_app {T : Scheme} (g : T ⟶ base) (x : ModulePoint line g) :
    minus.app T g x = -x := by
  change x ≫ (Scheme.Modules.pullback g).map (-𝟙 line) = _
  rw [Functor.map_neg,CategoryTheory.Functor.map_id,Preadditive.comp_neg,Category.comp_id]

/-- 負の恒等は状態写像に使用できる。 -/
theorem minus_linear : Carrier.linearMaps base minus := ⟨_,rfl⟩

/-- 二乗は全テストで負元を保つという式に反する。 -/
theorem not_odd :
    ¬ ∀ (T : Scheme) (g : T ⟶ base) (x : ModulePoint line g),
      square.app T g (-x) = -square.app T g x := by
  intro h
  let R := Γ(base, ⊤)
  let e := sheafAffineAlgebraPointEquiv line line_finiteLocallyFree.quasiCoherent chart lineBasis R
  let g := sheafAffineAlgebraTest chart R
  let x := e.symm (fun _ => 1)
  have sq (y : ModulePoint line g) : e (square.app _ g y) () = (e y ()) ^ 2 := by
    simpa only [e,g,Equiv.symm_apply_apply] using square_affine R (e y)
  have neg (y : ModulePoint line g) : e (-y) = -(e y) :=
    affine_neg _ _ _ _ _ y
  have b := congrArg (fun y => e y ()) (h _ g x)
  change e (square.app _ g (-x)) () = e (-square.app _ g x) () at b
  rw [sq,neg,neg,Pi.neg_apply,Pi.neg_apply,sq,show e x = _ from e.apply_symm_apply _] at b
  have c := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom b
  simp only [map_pow,map_neg,map_one] at c
  norm_num at c

/-- 同じ担体の射で線形性の否定も検査する。 -/
theorem not_linear : ¬ Carrier.linearMaps base power :=
  fun h => not_odd (fun _ g x => linear_neg h g x)

end Test

end SHIGURE.Transport.Execution.Marked.Poly
