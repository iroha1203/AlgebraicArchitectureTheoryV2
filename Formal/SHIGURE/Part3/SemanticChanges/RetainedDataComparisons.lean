import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedFiberConsumers
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedCoefficientTowerSquares

/-! # 定理7.6 の通常 Tensor 共有データと係数比較

各理論の共有逆像を別々に取る。元の共有データを空 Law 表示のモデルと見て、
同じ逆像での二つの固定正方形を貼り合わせる。

## Implementation notes

定理7.6の共有データに余分な Law を仮定せずに既存の固定部分の
比較を使うため、名前だけの理論でそのデータをモデルとして評価する。
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident) (names : ∀ i, Subsignature K (A.presentation i).signature)
  (i : J) (R : CommAlgCat.{u} k) (D : TensorStructure R K)

local notation "freeTheory" => sharedPrimitiveTheory (names i)
local notation "shared" => RetainedPointwise.rawSharedContext (K := freeTheory)
  (B := A.presentation i) (names i) (names i) (U.val i)
local notation "pin" => RetainedPointwise.retainedNames (K := freeTheory) (names i) (U.val i)
local notation "datum" => RetainedPointwise.retainedData (K := freeTheory) (names i) (U.val i) R D

/-- Theorem 7.6 data helper. An empty Law family admits any original tensor datum as a model with
the prescribed preimage reduct. -/
private def freeSharedPoint : FixedModels (P := freeTheory) (shared).names R datum :=
  ⟨⟨D, fun l => nomatch l⟩, rfl⟩

/-- Theorem 7.6 unit square. Compare the model and the Law-free shared point on their common
preimage to restrict the native scalar unit. -/
theorem retainedCoefficientUnit_square (X : Models ident U names R D i) :
    (fixedReduct (P := (U.val i).selected) pin R).map ((modelScalarUnit (U.val i).selected R).hom.app X.val) ≫ eqToHom X.property =
      eqToHom (((coefficientAt ident U names (𝟙 R) D i).obj X).property) ≫
        (TensorTheory.pullback (Substitution.ofNames (k := R) (shared).names.val)).map (fixedDataUnit R D).hom := by
  let Y := freeSharedPoint ident U names i R D
  let Y' := (fixedCoefficientChange (P := freeTheory) (shared).names (𝟙 R) datum).obj Y
  have modelSquare := fixed_coefficient_unit_reduct_square (P := (U.val i).selected) pin R datum X
  have dataSquare := fixed_coefficient_unit_reduct_square (P := freeTheory) (shared).names R datum Y
  change (TensorTheory.pullback (Substitution.ofNames (k := R) (shared).names.val)).map (fixedDataUnit R D).hom ≫ 𝟙 _ =
    eqToHom Y'.property ≫ (fixedDataUnit R datum).hom at dataSquare
  rw [Category.comp_id] at dataSquare
  rw [modelSquare, dataSquare]
  simp only [← Category.assoc, eqToHom_trans]

variable {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)

/-- Theorem 7.6 tower square. The two fixed reduct identities identify the model compositor for
successive scalar extensions with the restricted shared data compositor. -/
theorem retainedCoefficientTower_square (X : Models ident U names R D i) :
    let Xb := (coefficientAt ident U names b D i).obj X
    let Xbc := (coefficientAt ident U names c ((fixedDataChange b).obj D) i).obj Xb
    let Xdirect := (coefficientAt ident U names (b ≫ c) D i).obj X
    (fixedReduct (P := (U.val i).selected) pin T).map ((modelScalarTower (U.val i).selected b c).hom.app X.val) ≫
        eqToHom Xdirect.property =
      eqToHom Xbc.property ≫ (TensorTheory.pullback (Substitution.ofNames (k := T) (shared).names.val)).map (fixedDataComposition b c D).hom := by
  let Y := freeSharedPoint ident U names i R D
  let localModel := (fixedCoefficientChange (P := (U.val i).selected) pin b datum).obj X
  let localIter := (fixedCoefficientChange (P := (U.val i).selected) pin c
    ((fixedDataChange b).obj datum)).obj localModel
  let localDirect := (fixedCoefficientChange (P := (U.val i).selected) pin (b ≫ c) datum).obj X
  let localData := (fixedCoefficientChange (P := freeTheory) (shared).names b datum).obj Y
  let dataIter := (fixedCoefficientChange (P := freeTheory) (shared).names c
    ((fixedDataChange b).obj datum)).obj localData
  let dataDirect := (fixedCoefficientChange (P := freeTheory) (shared).names (b ≫ c) datum).obj Y
  let Xb := (coefficientAt ident U names b D i).obj X
  let Xbc := (coefficientAt ident U names c ((fixedDataChange b).obj D) i).obj Xb
  let Xdirect := (coefficientAt ident U names (b ≫ c) D i).obj X
  exact NativeFixedReduct.reduct_tower_of_local_squares
    ((fixedReduct (P := (U.val i).selected) pin T).map ((modelScalarTower (U.val i).selected b c).hom.app X.val))
    ((TensorTheory.pullback (Substitution.ofNames (k := T) (shared).names.val)).map (fixedDataComposition b c D).hom) (fixedDataComposition b c datum).hom
    localIter.property localDirect.property Xbc.property Xdirect.property
    dataIter.property dataDirect.property
    (fixed_coefficient_tower_reduct_square (P := (U.val i).selected) pin b c datum X)
    (fixed_coefficient_tower_reduct_square (P := freeTheory) (shared).names b c datum Y)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
