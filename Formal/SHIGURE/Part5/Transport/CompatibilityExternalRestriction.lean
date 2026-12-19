import Formal.SHIGURE.Part5.Transport.CompatibilityExternalPaths
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContext

/-!
# 構成14.10c　支持のある理論同型上の固定部分図式の同定

## Implementation notes

第8章の外部同定を固定部分の各頂点で制限し、実行圏上の可換性を
理論の射と各代数での点に分けて証明する。全体の行列比較を仮定すると、
部分図式だけに指定された同定を扱えなくなるためである。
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

/-- 第8章で指定した理論の代表とその支持により固定部分の頂点同定を制限する。 -/
def vertex (j : K) :
    (diagram (smaller C) ((narrow C R).obj x)).obj (i.obj j) ≅
      (diagram (smaller C) ((narrow C R).obj y)).obj (i.obj j) :=
  indexedContextExternalEndpointIso D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support
    φ (i.obj j).as x.2 y.2 (α.app j) (base j)

/-- 設定14.9(4) の制限後の頂点同定は指定された理論の比較上にある。 -/
theorem vertex_base (j : K) :
    (vertex C i φ α base j).hom.base = (smaller C).original.theory.map φ (i.obj j).as :=
  indexedContextExternalEndpointIso_base D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support
    φ (i.obj j).as x.2 y.2 (α.app j) (base j)

/-- 制限した外部同定の自然性に使う。状態への作用は残した点で元の同定に等しい。 -/
theorem vertex_points (j : K) (L : Type u) [CommRing L] [Algebra R L]
    (z : PolynomialIndexedPoints.Points L
      ((diagram (smaller C) ((narrow C R).obj x)).obj (i.obj j))) :
    includePoint C y L (i.obj j) (PolynomialIndexedPoints.map L (vertex C i φ α base j).hom z) =
      PolynomialIndexedPoints.map L (α.hom.app j) (includePoint C x L (i.obj j) z) :=
  indexedContextExternalEndpointIso_points D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support
    φ (i.obj j).as x.2 y.2 (α.app j) (base j) L z

/-- 構成14.10c の宣言制限は固定部分の任意の射で外部同定の可換式を保つ。 -/
theorem vertex_naturality {j l : K} (f : j ⟶ l) :
    (diagram (smaller C) ((narrow C R).obj x)).map (i.map f) ≫
        (vertex C i φ α base l).hom =
      (vertex C i φ α base j).hom ≫ (diagram (smaller C) ((narrow C R).obj y)).map (i.map f) := by
  apply PolynomialIndexedPoints.hom_ext
  · rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, vertex_base, vertex_base]
    exact theory_path (smaller C) ((narrow C R).obj x) ((narrow C R).obj y) φ (i.map f)
  · intro L _ _
    funext z
    apply includePoint_injective C y L (i.obj l)
    simp only [PolynomialIndexedPoints.map_comp, Function.comp_apply]
    rw [vertex_points, includePoint_path, includePoint_path, vertex_points]
    have h := congrArg (fun t => PolynomialIndexedPoints.map L t) (α.hom.naturality f)
    simpa only [PolynomialIndexedPoints.map_comp, Function.comp_apply] using
      congrFun h (includePoint C x L (i.obj j) z)

/-- 設定14.9(4) の固定同定の宣言制限。元の自然同型と各頂点の理論射の指定を用いる。 -/
def restrictIso :
    i ⋙ diagram (smaller C) ((narrow C R).obj x) ≅
      i ⋙ diagram (smaller C) ((narrow C R).obj y) :=
  NatIso.ofComponents (vertex C i φ α base) (fun f => vertex_naturality C i φ α base f)

/-- 固定同定の係数変更との比較に使う、制限した自然同型の頂点での計算式。 -/
theorem restrictIso_app (j : K) :
    (restrictIso C i φ α base).app j = vertex C i φ α base j := rfl

end Compatibility.External
end SHIGURE.Transport.Constraint
