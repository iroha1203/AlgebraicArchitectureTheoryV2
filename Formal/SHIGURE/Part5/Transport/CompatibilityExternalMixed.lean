import Formal.SHIGURE.Part5.Transport.CompatibilityContext
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientNaturality

/-!
# 構成14.10c　固定部分の係数変更と宣言制限の比較

## Implementation notes

二つの表示に対する第8章の等式を固定部分へ送る。各頂点ではこの比較が
実際の係数変更と制限の比較の成分に一致することを示す。これにより
意味図式の亜群の合成を繰り返し計算する必要がなくなる。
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
variable (b : R →ₐ[k] S)

/-- 設定14.9(4) の固定部分における比較は、第8章の意味図式の等式に由来する。 -/
def mixed (x : Native D R) :
    i ⋙ diagram (smaller C) ((narrow C S).obj ((move D b).obj x)) ≅
      i ⋙ diagram (smaller C) ((move (smaller C) b).obj ((narrow C R).obj x)) :=
  eqToIso (congrArg (fun z : Native (smaller C) S => i ⋙ diagram (smaller C) z)
    (indexedContextCoefficient_object D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) b x))

/-- 固定部分の比較を各頂点で計算する補題。図式の等式を成分へ移す。 -/
private theorem eq_app {A B M : Type*} [Category A] [Category B] (d : M → A ⥤ B)
    {x y : M} (h : x = y) (j : A) :
    (eqToIso (congrArg d h)).app j = eqToIso (congrArg (fun z => (d z).obj j) h) := by
  subst y
  rfl

/-- 固定部分に移した標準比較は、第8章の実際の比較を各頂点で読んだもの。 -/
theorem mixed_app (x : Native D R) (j : K) :
    (mixed C i b x).app j =
      externalEndpointContextCoefficientActualVertexIso D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support b x (i.obj j).as := by
  refine Eq.trans (eq_app (fun z : Native (smaller C) S => i ⋙ diagram (smaller C) z)
    (indexedContextCoefficient_object D.spec
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) b x) j) ?_
  exact (externalEndpointContextCoefficientVertexIso_app D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support b x (i.obj j).as).symm

end Compatibility.External
end SHIGURE.Transport.Constraint
