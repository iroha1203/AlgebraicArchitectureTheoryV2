import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.ZeroDegree
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Families
import Formal.SHIGURE.Part5.Diagnostics.GlueArea

/-!
# 例20.15　唯一のラベルの低次コホモロジー

## Implementation notes

定理16.24 の複体は一ラベルの場合も関数族で与えられる。零次では
頂点関数から閉元を作る同型を明記し、一次では定理20.13 の成分同型で
零性を移す。これにより定理16.24 の連結射にそのまま代表元を渡せる。
-/

namespace SHIGURE.LawSupport

open Diagnostic Diagnostic.Gluing
universe u v r
noncomputable section
variable {K : Cells.{u}} {T : Type v} (P : Area K T Unit) (Λ : Type r) [Field Λ]

/-- 例20.15 の零次の閉元を一つの頂点関数から作る。 -/
def singleClosed :
    LinearMap.ker ((P.cells ()).d0 Λ) ≃ₗ[Λ] LinearMap.ker ((P.complex Λ).d 0 1).hom where
  toFun x := ⟨fun _ => x.val, by
    rw [LinearMap.mem_ker, Family.complex_d_zero]
    funext l
    exact x.property⟩
  invFun x := ⟨x.val (), by
    obtain ⟨x, h⟩ := x
    rw [LinearMap.mem_ker, Family.complex_d_zero] at h
    exact congrFun h ()⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 例20.15 で零次の閉元の各ラベルの値は入力した頂点関数。 -/
theorem singleClosed_value (x : LinearMap.ker ((P.cells ()).d0 Λ)) :
    (singleClosed P Λ x).val () = x.val := rfl

/-- 例20.15 で唯一のラベルの閉元を定義16.1 の零次の類に送る同型。 -/
def singleClass :
    LinearMap.ker ((P.cells ()).d0 Λ) ≃ₗ[Λ] (P.complex Λ).homology 0 :=
  (singleClosed P Λ).trans (Specified.zeroEquiv (P.complex Λ)
    (Three.isZero_X (Family.short P.cells Λ) (-1) (by decide) (by decide) (by decide)))

/-- 例20.15 で唯一のラベルから作った類の代表。 -/
theorem singleClass_apply (x : LinearMap.ker ((P.cells ()).d0 Λ)) :
    singleClass P Λ x = classOf (P.complex Λ) 0 (singleClosed P Λ x) := rfl

/-- 例20.15 の単一ラベルの領域で、可視セル系の一次の消滅を複体に移す。 -/
theorem single_zero (h : Subsingleton (((P.cells ()).cochains Λ).homology 1)) :
    Subsingleton ((P.complex Λ).homology 1) :=
  ⟨fun _ _ => (h1Equiv P.cells Λ).injective (funext fun _ => h.elim _ _)⟩

end
end SHIGURE.LawSupport
