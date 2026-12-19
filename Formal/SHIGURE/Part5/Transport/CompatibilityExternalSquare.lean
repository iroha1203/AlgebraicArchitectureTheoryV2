import Formal.SHIGURE.Part5.Transport.CompatibilityExternalChange
import Formal.SHIGURE.Part5.Transport.CompatibilityExternalMixed

/-!
# 構成14.10c　固定部分図式の外部同定と係数変更の可換性

## Implementation notes

固定部分の係数変更は実行図式の標準比較を介して行う。制限と係数変更を比較する縦辺も
第8章の実際の比較を部分図式へ送って得る。頂点での点の作用だけでは理論成分を
決定できないため、外部同定に対する第8章の同型の等式を用いる。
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

/-- 二つの成分を同一視した際、その理論射の指定に依存する制限も同一視できる。 -/
private theorem certified {A B : Type*} (P : A → Prop) (F : (a : A) → P a → B)
    {a b : A} (h : a = b) (ha : P a) (hb : P b) : F a ha = F b hb := by
  subst b
  rfl

/-- 係数変更後に制限した同定を第8章の頂点での計算式に移す。 -/
theorem restrict_change_app (j : K) :
    (restrictIso C i (x := (move D b).obj x) (y := (move D b).obj y) φ
      (changeIso i α b) (changeIso_base i φ α base b)).app j =
      externalEndpointCoefficientThenContext D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support
      (D := x) (E := y) φ (i.obj j).as (α.app j) (base j) b := by
  exact certified
    (fun t : (diagram D ((move D b).obj x)).obj (i.obj j) ≅
      (diagram D ((move D b).obj y)).obj (i.obj j) =>
      t.hom.base = D.original.theory.map φ (i.obj j).as)
    (indexedContextExternalEndpointIso D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support
      φ (i.obj j).as ((move D b).obj x).2 ((move D b).obj y).2)
    (changeIso_app i α b j) (changeIso_base i φ α base b j)
    ((externalEndpointCoefficientIso_base D.spec D.shape D.same b (D := x) (E := y)
      (i.obj j).as (α.app j)).trans (base j))

/-- 自然同型の等式の証明を同型のまま各対象で行う。 -/
private theorem by_app {A B : Type*} [Category A] [Category B]
    {F G : A ⥤ B} {a b : F ≅ G} (h : ∀ j, a.app j = b.app j) : a = b :=
  Iso.ext (NatTrans.ext (funext fun j => congrArg Iso.hom (h j)))

/-- 構成14.10c、設定14.9(4)。指定された理論同型上の固定部分の同定に対し、
係数変更と宣言制限の二つの順序を、自然同型全体の等式として比較する。 -/
theorem restrictIso_change :
    restrictIso C i (x := (move D b).obj x) (y := (move D b).obj y) φ
      (changeIso i α b) (changeIso_base i φ α base b) ≪≫ mixed C i b y =
      mixed C i b x ≪≫ changeIso (D := smaller C) i (restrictIso C i φ α base) b := by
  apply by_app
  intro j
  rw [NatIso.trans_app, NatIso.trans_app, restrict_change_app, mixed_app, mixed_app,
    changeIso_app, restrictIso_app]
  exact indexedContextExternalEndpointCoefficient_naturalComponent D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support
    (D := x) (E := y) φ (i.obj j).as (α.app j) (base j) b

end Compatibility.External
end SHIGURE.Transport.Constraint
