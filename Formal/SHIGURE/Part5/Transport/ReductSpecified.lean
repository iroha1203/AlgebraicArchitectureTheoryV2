import Formal.SHIGURE.Part5.Transport.ReductFunctor

/-!
# 構成14.10c　指定された宣言制限に対する可換式

## Implementation notes

定義8.1の文脈依存の規則では各係数で記録の制限が指定される。
その場合には各環内で第8章の座標を読む条件だけで、係数正方形の等式を得る。
この議論には、逆元の正しい全構造比較に関する不変性を必要としない。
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
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct
variable [Algebra k R] [Algebra k S] [Algebra k U]

variable {D : Input k} (C : Plan D)

/-- 端点の異なる行列の同定に係数変更を適用する。 -/
private theorem map_heq {i j i' j' : D.Index} (b : R →ₐ[k] S)
    (e : i = i') (d : j = j') {f : Label D R i j} {g : Label D R i' j'} (h : HEq f g) :
    HEq (f.map b.toRingHom) (g.map b.toRingHom) := by
  subst i' j'
  exact heq_of_eq (congrArg (Label.map b.toRingHom) (eq_of_heq h))

/-- 各環内で指定された宣言制限が同じ座標と行列を保持すれば、
異なる係数環を結ぶ正方形は比較射まで含めて厳密に可換である。 -/
theorem specified_square {t : Terms D} {u : Terms (smaller C)}
    (h : Coherent t R) (g : Coherent u R) (h' : Coherent t S) (g' : Coherent u S)
    (b : R →ₐ[k] S) :
    letI := rawGroupoid D t h
    letI := rawGroupoid (smaller C) u g
    letI := rawGroupoid D t h'
    letI := rawGroupoid (smaller C) u g'
    ∀ (L : Raw D R ⥤ Raw (smaller C) R) (M : Raw D S ⥤ Raw (smaller C) S),
      (∀ x, L.obj x = rawSelect C x) →
      (∀ x, M.obj x = rawSelect C x) →
      (∀ {x y} (f : x ⟶ y), HEq (L.map f).val (labelSelect C f.val)) →
      (∀ {x y} (f : x ⟶ y), HEq (M.map f).val (labelSelect C f.val)) →
      L ⋙ rawFunctor (smaller C) u g g' b = rawFunctor D t h h' b ⋙ M := by
  letI := rawGroupoid D t h
  letI := rawGroupoid (smaller C) u g
  letI := rawGroupoid D t h'
  letI := rawGroupoid (smaller C) u g'
  intro L M l m p q
  have obj (x : Raw D R) :
      rawMap (smaller C) b (L.obj x) = M.obj (rawMap D b x) := by
    rw [l,m,rawSelect_change]
  refine Functor.hext obj ?_
  intro x y f
  apply comparison_heq (P := Corresponds u) (obj x) (obj y)
  exact (map_heq b (congrArg Raw.index (l x)) (congrArg Raw.index (l y)) (p f)).trans
    ((heq_of_eq (labelSelect_map C b.toRingHom f.val).symm).trans
      (q ((rawFunctor D t h h' b).map f)).symm)

end Reduct
end SHIGURE.Transport.Constraint
