import Formal.SHIGURE.Part5.Transport.ConstraintTensorSquare

/-!
# 構成14.10c　全行列での関手の照合

## Implementation notes

忘却関手の対象単射性と忠実性を使い、係数変更と宣言制限の照合を元の多項式記録上で行う。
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
namespace Tensor
variable [Algebra k R] [Algebra k S] [Algebra k U]
universe v w
variable {A : Type v} [Category.{w} A] (D : Input k)

/-- 等しい関手は同じ比較を与える。 -/
private theorem same_map {F G : A ⥤ Record D R} (h : F = G) {x y : A} (f : x ⟶ y) :
    HEq (F.map f) (G.map f) := by
  subst G
  rfl

/-- 忘却後の比較が一致する場合の復元。 -/
private theorem same_hom {x y z t : Record (input D) R} (hx : x = z) (hy : y = t)
    {f : x ⟶ y} {g : z ⟶ t} (h : HEq ((inclusion D R).map f) ((inclusion D R).map g)) :
    HEq f g := by
  subst z t
  exact heq_of_eq ((fullyFaithful D R).map_injective (eq_of_heq h))

/-- 忘却後の関手の等式はテンソル記録への関手の等式を与える。 -/
theorem inclusion_cancel {F G : A ⥤ Record (input D) R}
    (h : F ⋙ inclusion D R = G ⋙ inclusion D R) : F = G := by
  have obj (x : A) : F.obj x = G.obj x :=
    underlying_injective D (congrArg (fun J => J.obj x) h)
  refine Functor.hext obj ?_
  intro x y f
  exact same_hom D (obj x) (obj y) (same_map D h f)


end Tensor
end SHIGURE.Transport.Constraint
