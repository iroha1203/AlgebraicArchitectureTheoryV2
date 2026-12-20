import Formal.SHIGURE.Part5.Geometry.CopyFiber
import Formal.SHIGURE.Part5.Geometry.CopyHomology

/-!
# 定理D.3　幾何点の一次コホモロジーの有限直和

## Implementation notes

コピーの数は有限なので直和に依存関数型を使う。定理16.9 の茎の比較の後、
定義16.1 の実際の値ブロックを分ける。各コピーで定理16.3 による有限次元性を使い、
次元の加法性を適用する。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Copies

variable {I : Type} [Finite I] {S : I → Type} [∀ i, Finite (S i)]
  {K : I → Cells.{0}} (U : ∀ i, Support (K i) (S i)) (h : ∀ i, (U i).FaceMono)
  {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (a : ∀ i, S i → A) (Λ : Type) (x : Spec (.of Ω) ⟶ Spec (.of A))

/-- 定理D.3 の一次コホモロジーの直和。幾何点の体とは独立な可換環で成立する。 -/
def fiberEquiv [CommRing Λ] :
    (fiber U h a Λ x).homology 1 ≃ₗ[Λ] (∀ i, (partFiber U h a Λ x i).homology 1) :=
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{1} Λ) (ComplexShape.up ℤ) 1
  (H.mapIso (fiberIso U h a Λ x)).toLinearEquiv.trans
    ((homologyEquiv U h (eval a x) Λ).trans
      (LinearEquiv.piCongrRight fun i => (H.mapIso (partFiberIso U h a Λ x i).symm).toLinearEquiv))

/-- 定理D.3 のコピーごとの次元の和。空の直和も含めて同じ係数体で測る。 -/
theorem finrank_fiber [Field Λ] [Fintype I] :
    Module.finrank Λ ((fiber U h a Λ x).homology 1) =
      ∑ i, Module.finrank Λ ((partFiber U h a Λ x i).homology 1) := by
  haveI := finite_partFiber U h a x Λ
  rw [(fiberEquiv U h a Λ x).finrank_eq]
  exact Module.finrank_pi_fintype Λ

end SHIGURE.Diagnostic.Copies
