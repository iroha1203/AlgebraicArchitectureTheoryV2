import Formal.SHIGURE.Part5.Transport.CompatibilityExternalEquality
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFamilyNativeSquare

/-!
# 構成14.10c　始域固定・終域固定の実際の同定の一致

## Implementation notes

第8章の印付き端点関手は共通の図式形における頂点で比較できる。
その比較を、共通表示への二つの同型を消去して、実際の端点ファイバーにある
同定そのものの一致へ戻す。両端に同じ計算を適用する。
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

open FinitePolynomialConditionalAffine

/-- 外部端点の同定を比較する補題。頂点での等式を両端の表示の同型で取り消す。 -/
private theorem of_shape {A B : Type*} [Category B] (F : A → Core B) (G : A → B)
    (p : ∀ x, (F x).of ≅ G x) {X Y X' Y' : A}
    (s : X = X') (t : Y = Y') (a : F X ≅ F Y) (b : F X' ≅ F Y')
    (h : ((p X).symm ≪≫ a.hom.iso ≪≫ p Y) ≪≫ eqToIso (congrArg G t) =
      eqToIso (congrArg G s) ≪≫ ((p X').symm ≪≫ b.hom.iso ≪≫ p Y')) :
    HEq a b := by
  subst X' Y'
  have u := eq_of_heq (heq_of_square ⟨_,rfl⟩ ⟨_,rfl⟩ h)
  apply heq_of_eq
  apply Iso.ext
  apply Core.hom_ext
  apply (cancel_mono (p Y).hom).mp
  apply (cancel_epi (p X).inv).mp
  exact congrArg Iso.hom u

variable (e : D.shape.Edge) (p : EndpointChoice) (y : Native D R) (b : R →ₐ[k] S)
  (support : IndexedEndpointQuotientSupport D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) C.support y.1 (selectedVertex D.shape e p))

local notation "reducedSpecs" => indexedDiagramContextSpecs D.spec
    (fun i => Selection.names (C.atIndex i)) (fun i => Selection.trees (C.atIndex i))
    (fun i => Selection.closed (C.atIndex i)) (fun i => Selection.sorts (C.atIndex i))
    (fun i => Selection.totals (C.atIndex i)) (fun i => Selection.quantities (C.atIndex i))
    (fun i => Selection.extra (C.atIndex i)) (fun i => Selection.units (C.atIndex i))
local notation "reducedOriginal" => indexedContextOriginalDiagramIndex D.spec D.shape D.same D.original
    (fun i => Selection.names (C.atIndex i)) (fun i => Selection.trees (C.atIndex i))
    (fun i => Selection.closed (C.atIndex i)) (fun i => Selection.sorts (C.atIndex i))
    (fun i => Selection.totals (C.atIndex i)) (fun i => Selection.quantities (C.atIndex i))
    (fun i => Selection.extra (C.atIndex i)) (fun i => Selection.units (C.atIndex i)) C.support
local notation "firstCoeff" => endpointCoefficientThenContextFunctor D.spec D.shape D.same D.original e p
    (fun i => Selection.names (C.atIndex i)) (fun i => Selection.trees (C.atIndex i))
    (fun i => Selection.closed (C.atIndex i)) (fun i => Selection.sorts (C.atIndex i))
    (fun i => Selection.totals (C.atIndex i)) (fun i => Selection.quantities (C.atIndex i))
    (fun i => Selection.extra (C.atIndex i)) (fun i => Selection.units (C.atIndex i)) C.support y b support
local notation "firstContext" => endpointContextThenCoefficientFunctor D.spec D.shape D.same D.original e p
    (fun i => Selection.names (C.atIndex i)) (fun i => Selection.trees (C.atIndex i))
    (fun i => Selection.closed (C.atIndex i)) (fun i => Selection.sorts (C.atIndex i))
    (fun i => Selection.totals (C.atIndex i)) (fun i => Selection.quantities (C.atIndex i))
    (fun i => Selection.extra (C.atIndex i)) (fun i => Selection.units (C.atIndex i)) C.support y b support
local notation "sameModel" => indexedContextCoefficient_object D.spec
    (fun i => Selection.names (C.atIndex i)) (fun i => Selection.trees (C.atIndex i))
    (fun i => Selection.closed (C.atIndex i)) (fun i => Selection.sorts (C.atIndex i))
    (fun i => Selection.totals (C.atIndex i)) (fun i => Selection.quantities (C.atIndex i))
    (fun i => Selection.extra (C.atIndex i)) (fun i => Selection.units (C.atIndex i)) b

/-- 設定14.9(4)。比較の導出が支持された第8章の印付き端点族では、
始域・終域いずれの固定でも、二経路が運ぶ端点同定は表示の等式に沿って一致する。 -/
theorem endpoint_change_heq
    (x : MarkedIndexedEndpoint D.spec D.shape D.same D.original e p y) :
    letI := indexedSemanticGroupoid (R := S) reducedSpecs D.shape D.same reducedOriginal
    HEq ((firstCoeff).obj x).iso ((firstContext).obj x).iso := by
  letI := indexedSemanticGroupoid (R := S) reducedSpecs D.shape D.same reducedOriginal
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  let F := FinitePolynomialConditional.endpoint (R := S)
    reducedSpecs D.shape D.same reducedOriginal e p
  let G := fun z : Native (smaller C) S =>
    (diagram (smaller C) z).obj ⟨selectedVertex D.shape e p⟩
  exact of_shape F.obj G
    (endpointAtShapeIso (R := S) reducedSpecs D.shape D.same reducedOriginal e p)
    (sameModel x.1.fst) (sameModel y) ((firstCoeff).obj x).iso ((firstContext).obj x).iso
    (endpointCoefficientContextFamily_nativeSquare D.spec D.shape D.same D.original e p
      (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
      (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
      (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
      (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support y b support x)

end Compatibility.External
end SHIGURE.Transport.Constraint
