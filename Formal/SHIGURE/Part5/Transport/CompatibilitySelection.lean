import Formal.SHIGURE.Part5.Transport.CompatibilityTower
import Formal.SHIGURE.Part5.Transport.CompatibilityAction
import Formal.SHIGURE.Part5.Transport.CompatibilityFunctor
import Formal.SHIGURE.Part5.Transport.CompatibilityFixed

/-!
# 構成14.10c　指定された固定部分図式の係数変更の整合

## Implementation notes

一段と二段の比較を自然同型として照合する。両側の関手は各段の標準同定で揃える。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
open CategoryTheory.Functor
variable (D : Input k) {K : Type*} [Category K] (i : K ⥤ D.shape.Execution)

/-- 指定された固定部分図式の係数変更の単位との整合。 -/
theorem selection_unit :
    selectIso D i (AlgHom.id k R) =
      eqToIso ((congrArg (fun T => T ⋙ Constraint.select D i R) (admitted_id (R := R) D)).trans
        (congrArg (fun T => Constraint.select D i R ⋙ T) (fixed_unit (R := R) K).symm)) :=
  unit (admitted_id (R := R) D) (fixed_unit (R := R) K) (select_eq D i (AlgHom.id k R))

/-- 指定された固定部分図式の係数変更の合成との整合。 -/
theorem selection_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    via (selectIso D i b) (selectIso D i c) (fixed_comp K b.toRingHom c.toRingHom) =
    eqToIso (congrArg (fun T => T ⋙ Constraint.select D i U) (admitted_comp D b c)) ≪≫
      selectIso D i (c.comp b) :=
  tower (admitted_comp D b c) (fixed_comp K b.toRingHom c.toRingHom)
    (select_eq D i b) (select_eq D i c) (select_eq D i (c.comp b))


end Compatibility
end SHIGURE.Transport.Constraint
