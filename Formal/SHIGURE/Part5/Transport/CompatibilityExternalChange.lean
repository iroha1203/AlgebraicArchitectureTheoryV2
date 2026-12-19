import Formal.SHIGURE.Part5.Transport.CompatibilityExternalRestriction
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointCoefficient

/-!
# 構成14.10c　固定部分の同定の係数変更

## Implementation notes

固定部分の係数変更は実行図式の標準比較を介して行う。これにより両端の表示が
第8章の外部同定の係数変更の表示に一致する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open Restriction PolynomialIndexedNativeComparisons
namespace Compatibility.External
variable [Algebra k R] [Algebra k S]
variable {D : Input k} (C : Plan D)

variable {K : Type*} [Category K] (i : K ⥤ D.shape.Execution)
variable {x y : Native D R} (φ : x.1 ⟶ y.1)
  (α : i ⋙ diagram D x ≅ i ⋙ diagram D y)
  (base : ∀ j, (α.hom.app j).base = D.original.theory.map φ (i.obj j).as)
variable (b : R →ₐ[k] S)

/-- 設定14.9(2) の成分ごとの像を、係数変更後の二つの固定部分の間に移す。 -/
def changeIso :
    i ⋙ diagram D ((move D b).obj x) ≅ i ⋙ diagram D ((move D b).obj y) :=
  CategoryTheory.Functor.isoWhiskerLeft i (diagramChange D b x) ≪≫
    CategoryTheory.Functor.isoWhiskerRight α (totalFunctor b.toRingHom) ≪≫
      (CategoryTheory.Functor.isoWhiskerLeft i (diagramChange D b y)).symm

/-- 固定部分での係数変更の各成分は第8章の外部同定の係数変更そのものである。 -/
theorem changeIso_app (j : K) :
    (changeIso i α b).app j =
      externalEndpointCoefficientIso D.spec D.shape D.same b (D := x) (E := y)
        (i.obj j).as (α.app j) := by
  apply Iso.ext
  rfl

include base in
/-- 設定14.9(4) の支持のために、係数変更後も同じ翻訳の代表を使える。 -/
theorem changeIso_base (j : K) :
    ((changeIso i α b).hom.app j).base = D.original.theory.map φ (i.obj j).as := by
  change ((changeIso i α b).app j).hom.base = _
  rw [changeIso_app]
  exact (externalEndpointCoefficientIso_base D.spec D.shape D.same b (D := x) (E := y)
    (i.obj j).as (α.app j)).trans (base j)

end Compatibility.External
end SHIGURE.Transport.Constraint
