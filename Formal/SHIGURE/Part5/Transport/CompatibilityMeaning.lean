import Formal.SHIGURE.Part5.Transport.CompatibilityTower
import Formal.SHIGURE.Part5.Transport.CompatibilityAction
import Formal.SHIGURE.Part5.Transport.CompatibilityFunctor
import Formal.SHIGURE.Part5.Transport.CompatibilityEndpoints

/-!
# 構成14.10c　両端点と意味射の係数変更の整合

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
variable (D : Input k) (e : D.shape.Edge)

/-- 両端点と意味射の係数変更の単位との整合。 -/
theorem meaning_unit :
    endpoints D e (AlgHom.id k R) =
      eqToIso ((congrArg (fun T => T ⋙ meaning D R e) (admitted_id (R := R) D)).trans
        (congrArg (fun T => meaning D R e ⋙ T) (change_unit (R := R)).symm)) :=
  unit (admitted_id (R := R) D) (change_unit (R := R)) (meaning_eq D e (AlgHom.id k R))

/-- 両端点と意味射の係数変更の合成との整合。 -/
theorem meaning_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    via (endpoints D e b) (endpoints D e c) (change_comp b.toRingHom c.toRingHom) =
    eqToIso (congrArg (fun T => T ⋙ meaning D U e) (admitted_comp D b c)) ≪≫
      endpoints D e (c.comp b) :=
  tower (admitted_comp D b c) (change_comp b.toRingHom c.toRingHom)
    (meaning_eq D e b) (meaning_eq D e c) (meaning_eq D e (c.comp b))


end Compatibility
end SHIGURE.Transport.Constraint
