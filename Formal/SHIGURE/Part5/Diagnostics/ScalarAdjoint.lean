import Formal.SHIGURE.Part5.Diagnostics.HodgeInput
import Formal.SHIGURE.Part5.Diagnostics.PeriodComparison

/-!
# 系16.16a　生成比較と微分の可換式の随伴

## Implementation notes

命題16.2 の比較は粗から細へ向かう。各次数で選んだ内積に対して、微分と
比較の成分をともに `Hodge.differential` で座標に移す。可換式全体の随伴を
取れば、比較が可逆でも等長でもない場合にも細から粗への可換式が得られる。
代数的双対による周期の比較は `Input.period_adjoint` が扱う。
-/

open CategoryTheory
universe u v w y z r
noncomputable section
namespace SHIGURE.Diagnostic

variable {𝕜 : Type r} [RCLike 𝕜] {U V U' V' : Type*}
  [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedAddCommGroup U'] [NormedAddCommGroup V']
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V]
  [InnerProductSpace 𝕜 U'] [InnerProductSpace 𝕜 V']

namespace Hodge

/-- 系16.16a の比較を支える座標微分の補題。定理16.16 の有限次元内積座標で
コチェイン写像の可換式 `F.comm` に合成の随伴公式を適用する。 -/
theorem adjoint_differential_comm {C D : CochainComplex (ModuleCat.{u} 𝕜) ℤ} (F : C ⟶ D)
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    [FiniteDimensional 𝕜 U'] [FiniteDimensional 𝕜 V']
    {p q : ℤ} (i : C.X p ≃ₗ[𝕜] U) (j : C.X q ≃ₗ[𝕜] V)
    (i' : D.X p ≃ₗ[𝕜] U') (j' : D.X q ≃ₗ[𝕜] V') :
    (differential (F.f p) i i').adjoint.comp (differential (D.d p q) i' j').adjoint =
      (differential (C.d p q) i j).adjoint.comp (differential (F.f q) j j').adjoint := by
  rw [← LinearMap.adjoint_comp, ← LinearMap.adjoint_comp]
  apply congrArg
  ext x
  obtain ⟨x, rfl⟩ := i.surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, differential_apply, differential_apply,
    differential_apply, differential_apply]
  exact congrArg j' (ConcreteCategory.congr_hom (F.comm p q) x)

end Hodge

namespace Input
open Hodge

/-- 系16.16a の生成比較の随伴と随伴微分の可換式。命題16.2 の粗視化・辺面整合・
支持整合と任意の実・複素内積を使い、四つの座標の有限次元性は定義16.1 の
有限データから `finite_coordinates` で得る。 -/
theorem comparison_adjoint_comm {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
    {T : Type w} {T' : Type y} {K M : Cells.{z}} (P : Input D K T) (Q : Input D M T')
    (m : CellMap K M) (ρ : T → T') (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support) (n : ℤ)
    (i : (Q.complex 𝕜).X n ≃ₗ[𝕜] U) (j : (Q.complex 𝕜).X (n+1) ≃ₗ[𝕜] V)
    (i' : (P.complex 𝕜).X n ≃ₗ[𝕜] U') (j' : (P.complex 𝕜).X (n+1) ≃ₗ[𝕜] V') :
    letI := Q.finite_coordinates 𝕜 _ i
    letI := Q.finite_coordinates 𝕜 _ j
    letI := P.finite_coordinates 𝕜 _ i'
    letI := P.finite_coordinates 𝕜 _ j'
    let F := P.comparison Q 𝕜 m ρ hq hm hs
    (differential (F.f n) i i').adjoint.comp
        (differential ((P.complex 𝕜).d n (n+1)) i' j').adjoint =
      (differential ((Q.complex 𝕜).d n (n+1)) i j).adjoint.comp
        (differential (F.f (n+1)) j j').adjoint := by
  letI := Q.finite_coordinates 𝕜 _ i
  letI := Q.finite_coordinates 𝕜 _ j
  letI := P.finite_coordinates 𝕜 _ i'
  letI := P.finite_coordinates 𝕜 _ j'
  exact adjoint_differential_comm (P.comparison Q 𝕜 m ρ hq hm hs) i j i' j'

end Input
end SHIGURE.Diagnostic
