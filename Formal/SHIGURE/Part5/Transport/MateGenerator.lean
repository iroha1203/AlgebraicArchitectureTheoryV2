import Formal.SHIGURE.Part5.Transport.MateDelta
import Formal.SHIGURE.Part5.Transport.MixedDelta

/-!
# 定理15.2　解釈の生成元に対する比較の値

## Implementation notes

単位で係数 1 を付け、混合比較で生成元を移し、余単位でスカラーを作用させる。係数環や解釈に可逆性は課さない。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck
open Multilinear Multilinear.Mixed Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  {A B : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (p : SingleOutput P) (q : SingleOutput Q) (b : A ⟶ B)

/-- 例15.2a で用いる生成元の式。任意の単一出力の解釈と任意の係数射に通用する。 -/
theorem delta_generator (X : Models P B) (s) (x : X.obj.carrier s) :
    ((deltaMap i p q b).app X).hom.onSort (i.onSort s)
        (Relative.image i ((restriction P b p).obj X) s x) =
      Relative.image i X s x := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  let M := (restriction P b p).obj X
  change ((generated (adjunction P p b) (adjunction Q q b) (delta i p q b)).app X).hom.onSort
    (i.onSort s) (Relative.image i M s x) = _
  rw [generated_app]
  change ((Relative.left i q B).map ((adjunction P p b).counit.app X)).hom.onSort (i.onSort s)
    (((delta i p q b).hom.app M).hom.onSort (i.onSort s)
      ((1 : B) ⊗ₜ[A] Relative.image i M s x)) = _
  rw [delta_one]
  refine (Relative.left_map i q ((adjunction P p b).counit.app X) s
    ((1 : B) ⊗ₜ[A] (show M.obj.carrier s from x))).trans ?_
  change Relative.image i X s ((1 : B) • x) = _
  rw [one_smul]

end SHIGURE.Transport.Beck
