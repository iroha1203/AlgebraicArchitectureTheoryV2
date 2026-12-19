import Formal.SHIGURE.Part5.Transport.CompatibilityStrict
import Formal.SHIGURE.Part5.Transport.RestrictionCoefficientComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientComparisons

/-!
# 構成14.10c　許容部分と意味図式に対する単位と合成

## Implementation notes

許容部分の包含が対象と射の両方で単射であることを使い、全記録の比較の係数変更を読む。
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
/-- 充満部分圏に入る二つの関手の一致は、包含との合成で判定できる。 -/
private theorem cancel {A B : Type*} [Category A] [Category B] (P : ObjectProperty B)
    {F G : A ⥤ P.FullSubcategory} (e : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have q (x : A) : F.obj x = G.obj x :=
    ObjectProperty.FullSubcategory.ext (Functor.congr_obj e x)
  refine CategoryTheory.Functor.ext q ?_
  intro x y f
  apply P.ι.map_injective
  have h := Functor.congr_hom e f
  change P.ι.map (F.map f) = _ at h
  rw [h, P.ι.map_comp, P.ι.map_comp, eqToHom_map, eqToHom_map]
  rfl

variable (D : Input k)

/-- 許容記録の係数変更の単位。 -/
theorem admitted_id :
    (reading D (AlgHom.id k R)).admitted = 𝟭 (Admitted D R) := by
  apply cancel
  exact congrArg ((forget D R).comp) (send_id (R := R) D)

/-- 許容記録の係数変更の合成。 -/
theorem admitted_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    (reading D b).admitted ⋙ (reading D c).admitted = (reading D (c.comp b)).admitted := by
  apply cancel
  exact congrArg ((forget D R).comp) (send_comp D b c)

/-- 独立な意味図式の係数変更の単位。 -/
theorem move_id : move D (AlgHom.id k R) = 𝟭 (Native D R) :=
  indexedSemanticCoefficientFunctor_id D.spec D.shape D.same D.original

/-- 独立な意味図式の係数変更の合成。 -/
theorem move_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    move D b ⋙ move D c = move D (c.comp b) :=
  indexedSemanticCoefficientFunctor_comp D.spec D.shape D.same D.original b c


end Compatibility
end SHIGURE.Transport.Constraint
