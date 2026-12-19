import Formal.SHIGURE.Part5.Transport.CompatibilityTower
import Formal.SHIGURE.Part5.Transport.CompatibilityFunctor
import Formal.SHIGURE.Part5.Transport.CompatibilityContext

/-!
# 構成14.10c　宣言制限と意味図式の係数変更の整合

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
open Restriction PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
open CategoryTheory.Functor
variable {D : Input k} (C : Plan D)

/-- 第8章の同じ係数・宣言制限比較を意味図式の関手として読む。 -/
def nativeIso (b : R →ₐ[k] S) :
    move D b ⋙ narrow C S ≅ narrow C R ⋙ move (smaller C) b :=
  indexedSemanticContextCoefficientIso D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support b

/-- 宣言制限と意味図式の係数変更の単位との整合。 -/
theorem narrow_unit :
    nativeIso C (AlgHom.id k R) =
      eqToIso ((congrArg (fun T => T ⋙ narrow C R) (move_id (R := R) D)).trans
        (congrArg (fun T => narrow C R ⋙ T) (move_id (R := R) (smaller C)).symm)) :=
  unit (move_id (R := R) D) (move_id (R := R) (smaller C)) (contextual C (AlgHom.id k R))

/-- 宣言制限と意味図式の係数変更の合成との整合。 -/
theorem narrow_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    (isoWhiskerLeft (move D b) (nativeIso C c) ≪≫
      isoWhiskerRight (nativeIso C b) (move (smaller C) c)) ≪≫
      eqToIso (congrArg (fun T => narrow C R ⋙ T) (move_comp (smaller C) b c)) =
    eqToIso (congrArg (fun T => T ⋙ narrow C U) (move_comp D b c)) ≪≫
      nativeIso C (c.comp b) :=
  tower (move_comp D b c) (move_comp (smaller C) b c)
    (contextual C b) (contextual C c) (contextual C (c.comp b))


end Compatibility
end SHIGURE.Transport.Constraint
