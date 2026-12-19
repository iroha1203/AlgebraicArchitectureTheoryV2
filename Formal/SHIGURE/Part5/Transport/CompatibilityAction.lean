import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetContextRowTransportCoherence

/-!
# 構成14.10c　変更亜群および図式圏の係数変更の単位と合成

## Implementation notes

第8章の全体圏の係数関手の単位・合成を、変更の両端と任意の固定図式へ移す。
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

/-- 変更とその両端の係数変更の単位。 -/
theorem change_unit :
    mapChanges (totalFunctor (RingHom.id R)) = 𝟭 _ := by
  rw [totalFunctor_id,mapChanges_id_eq]

/-- 変更とその両端の係数変更の合成。 -/
theorem change_comp (b : R →+* S) (c : S →+* U) :
    mapChanges (totalFunctor b) ⋙ mapChanges (totalFunctor c) =
      mapChanges (totalFunctor (c.comp b)) := by
  rw [← mapChanges_comp_eq,totalFunctor_comp]

variable (K : Type*) [Category K]

/-- 固定図式の係数変更の単位。 -/
theorem fixed_unit :
    (whiskeringRight K _ _).obj (totalFunctor (RingHom.id R)) = 𝟭 _ := by
  rw [totalFunctor_id]
  rfl

/-- 固定図式の係数変更の合成。 -/
theorem fixed_comp (b : R →+* S) (c : S →+* U) :
    (whiskeringRight K _ _).obj (totalFunctor b) ⋙
      (whiskeringRight K _ _).obj (totalFunctor c) =
      (whiskeringRight K _ _).obj (totalFunctor (c.comp b)) := by
  rw [← totalFunctor_comp]
  rfl


end Compatibility
end SHIGURE.Transport.Constraint
