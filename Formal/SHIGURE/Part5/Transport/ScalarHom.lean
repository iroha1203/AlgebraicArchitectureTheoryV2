import Formal.SHIGURE.Part5.Transport.ScalarLift

/-!
# 補題14.6a　構造保存写像の全単射

## Implementation notes

各担体上の全単射の両側に操作保存を課す。第7章で可変加群に値を取る
全域操作と量の双方に同じ操作保存の判定を用いる。
-/

open CategoryTheory SHIGURE.TensorRealization
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {σ : Signature.{u}} {A : TensorStructure R σ} {B : TensorStructure S σ}

/-- 係数拡張からの射を元の加群の像に制限する。 -/
def lower (f : extendStructure R S A ⟶ B) : A ⟶ restrict R B where
  onSort i := linear (A.carrier i) (B.carrier i) (f.onSort i)
  preservesTotal i := (operation_iff (M := A.carrier) (N := B.carrier)
    f.onSort (A.total i) (B.total i)).mp (f.preservesTotal i)
  preservesQuantity i := (operation_iff (M := A.carrier) (N := B.carrier)
    f.onSort (A.quantity i) (B.quantity i)).mp (f.preservesQuantity i)

/-- 制限した加群への射を各担体上で S 線形に延長する。 -/
def raise (g : A ⟶ restrict R B) : extendStructure R S A ⟶ B := by
  let f := fun i => (linear (A.carrier i) (B.carrier i)).symm (g.onSort i)
  have hf (i) : linear (A.carrier i) (B.carrier i) (f i) = g.onSort i :=
    (linear _ _).apply_symm_apply _
  refine ⟨f,fun i => (operation_iff (M := A.carrier) (N := B.carrier)
    f (A.total i) (B.total i)).mpr ?_,fun i => (operation_iff (M := A.carrier) (N := B.carrier)
    f (A.quantity i) (B.quantity i)).mpr ?_⟩
  · simp only [hf]
    exact g.preservesTotal i
  · simp only [hf]
    exact g.preservesQuantity i

/-- 全域多重線形構造の間での Hom の全単射。 -/
def hom (A : TensorStructure R σ) (B : TensorStructure S σ) :
    (extendStructure R S A ⟶ B) ≃ (A ⟶ restrict R B) where
  toFun := lower
  invFun := raise
  left_inv f := TensorStructure.Hom.ext (funext fun i =>
    (linear (A.carrier i) (B.carrier i)).symm_apply_apply (f.onSort i))
  right_inv g := TensorStructure.Hom.ext (funext fun i =>
    (linear (A.carrier i) (B.carrier i)).apply_symm_apply (g.onSort i))

/-- 余単位の構造保存射。 -/
def collapse (R : Type u) [CommRing R] [Algebra R S] (B : TensorStructure S σ) :
    extendStructure R S (restrict R B) ⟶ B :=
  (hom (restrict R B) B).symm (𝟙 _)

/-- 余単位は入力の係数で値を掛ける。 -/
theorem collapse_tmul (s : σ.SortType) (b : S) (x : B.carrier s) :
    (collapse R B).onSort s (b ⊗ₜ[R] (show (restrict R B).carrier s from x)) = b • x := rfl

end SHIGURE.Transport.Multilinear
