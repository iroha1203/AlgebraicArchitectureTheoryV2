import Formal.SHIGURE.Part5.Diagnostics.HodgeResidual
import Formal.SHIGURE.Part5.Diagnostics.LawSum

/-!
# 系16.16a　生成された各次数の内積と調和代表

## Implementation notes

標準座標の存在を有限次元性から証明し、適用には任意の線形座標を許す。標準内積だけに固定すると基底変更で同じノルムを保てず、本文の任意の選択を扱えない。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Input
open Hodge
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {K : Cells.{z}} (P : Input D K T) (𝕜 : Type r) [RCLike 𝕜] (n : ℤ)

/-- 系16.16a の有限次元の診断複体には各次数で内積を入れる座標を選べる。 -/
def hilbertCoords :
    (P.complex 𝕜).X n ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 ((P.complex 𝕜).X n))) := by
  letI := P.finite_X 𝕜 n
  exact (Module.finBasis 𝕜 ((P.complex 𝕜).X n)).equivFun.trans (WithLp.linearEquiv 2 𝕜 _).symm

/-- 系16.16a の基底から選ぶ内積座標は、同じ基底での係数を各成分に持つ。 -/
theorem hilbertCoords_apply (x : (P.complex 𝕜).X n) :
    letI := P.finite_X 𝕜 n
    ∀ t, P.hilbertCoords 𝕜 n x t = (Module.finBasis 𝕜 ((P.complex 𝕜).X n)).equivFun x t :=
  fun _ => rfl

/-- 系16.16a で選んだ任意の内積座標の有限次元性は定義16.1 の有限性から従う。 -/
theorem finite_coordinates {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (e : (P.complex 𝕜).X n ≃ₗ[𝕜] U) : FiniteDimensional 𝕜 U := by
  letI := P.finite_X 𝕜 n
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

variable {U V Y : Type*}
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup Y]
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 Y]
  (i : (P.complex 𝕜).X (n-1) ≃ₗ[𝕜] U) (j : (P.complex 𝕜).X n ≃ₗ[𝕜] V)
  (k : (P.complex 𝕜).X (n+1) ≃ₗ[𝕜] Y)

include i j k in
/-- 系16.16a の生成診断複体での定理16.16 の適用。
指定した内積で任意の閉元の調和代表が元の類を与え、最小残差を測る。 -/
theorem harmonic_residual (x : LinearMap.ker ((P.complex 𝕜).d n (n+1)).hom) :
    letI := P.finite_coordinates 𝕜 _ i
    letI := P.finite_coordinates 𝕜 _ j
    letI := P.finite_coordinates 𝕜 _ k
    let y := projection (P.complex 𝕜) n i j k x
    harmonicEquiv (P.complex 𝕜) n i j k y = classOf (P.complex 𝕜) n x ∧
      IsLeast (Set.range (fun c : (P.complex 𝕜).X (n-1) =>
        ‖j (x.val - (P.complex 𝕜).d (n-1) n c)‖)) ‖y.val‖ := by
  letI := P.finite_coordinates 𝕜 _ i
  letI := P.finite_coordinates 𝕜 _ j
  letI := P.finite_coordinates 𝕜 _ k
  exact ⟨harmonicClass_projection _ _ i j k x,isLeast_residual _ _ i j k x⟩

end SHIGURE.Diagnostic.Input
