import Formal.SHIGURE.Part5.Transport.ConstraintInput
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalCandidates

/-!
# 構成14.10c　生成辺の両端の自然性

## Implementation notes

設定14.9(2) の両端の同型と意味射の可換式を、変更亜群の一つの同型にまとめる。
端点の比較を別々に指定すると辺の可換性が別途必要になるため、第8章の
`edgeReadout` に対し、同じ図式の頂点等式と生成辺の等式を用いる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
open SHIGURE.ConstrainedChanges.FinitePolynomialConditional
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

universe u

noncomputable section

namespace SHIGURE.Transport.Constraint

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] (D : Input k)

/-- 構成14.10c の頂点比較は、定義8.5 で指定した翻訳間の全ての比較射に自然である。
`edgeIso` の両端に同じ共役計算を適用するための補題。 -/
theorem vertex_naturality (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ {x y : IndexedSemanticDiagram D.spec (R := R)} (γ : x ⟶ y) (v : D.shape.Vertex),
      (((indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b).map γ).vertexIso v).hom ≫
        eqToHom (vertexEquality D.spec D.shape D.same b y v) =
      eqToHom (vertexEquality D.spec D.shape D.same b x v) ≫
        (totalFunctor b.toRingHom).map (γ.vertexIso v).hom := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
  intro x y γ v
  change (vertexIso D.spec D.shape D.same D.original b γ v).hom ≫
        eqToHom (vertexEquality D.spec D.shape D.same b y v) = _
  rw [vertexIso_hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- 端点での標準比較を辺の left 成分の型で表す。 -/
theorem left_eq (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ (x : IndexedSemanticDiagram D.spec (R := R)),
    ((edgeReadout (R := S) D.spec D.shape D.same D.original e).obj
      ((indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b).obj x)).of.left =
      (totalFunctor b.toRingHom).obj
        ((edgeReadout (R := R) D.spec D.shape D.same D.original e).obj x).of.left :=
  fun x => vertexEquality D.spec D.shape D.same b x e.1

/-- 辺の left 成分を端点の写像に戻して自然性を確認する。 -/
theorem edge_left (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ {x y : IndexedSemanticDiagram D.spec (R := R)} (γ : x ⟶ y),
    ((edgeReadout (R := S) D.spec D.shape D.same D.original e).map
      ((indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b).map γ)).iso.hom.left ≫
          eqToHom (left_eq D e b y) =
        eqToHom (left_eq D e b x) ≫
          (totalFunctor b.toRingHom).map
            ((edgeReadout (R := R) D.spec D.shape D.same D.original e).map γ).iso.hom.left := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
  intro x y γ
  exact vertex_naturality D b γ e.1

/-- 端点での標準比較を辺の right 成分の型で表す。 -/
theorem right_eq (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ (x : IndexedSemanticDiagram D.spec (R := R)),
    ((edgeReadout (R := S) D.spec D.shape D.same D.original e).obj
      ((indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b).obj x)).of.right =
      (totalFunctor b.toRingHom).obj
        ((edgeReadout (R := R) D.spec D.shape D.same D.original e).obj x).of.right :=
  fun x => vertexEquality D.spec D.shape D.same b x e.2.1

/-- 辺の right 成分を端点の写像に戻して自然性を確認する。 -/
theorem edge_right (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ {x y : IndexedSemanticDiagram D.spec (R := R)} (γ : x ⟶ y),
    ((edgeReadout (R := S) D.spec D.shape D.same D.original e).map
      ((indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b).map γ)).iso.hom.right ≫
          eqToHom (right_eq D e b y) =
        eqToHom (right_eq D e b x) ≫
          (totalFunctor b.toRingHom).map
            ((edgeReadout (R := R) D.spec D.shape D.same D.original e).map γ).iso.hom.right := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
  intro x y γ
  exact vertex_naturality D b γ e.2.1

/-- 生成辺を読む関手の対象での正方形。 -/
theorem edge_square (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ (x : IndexedSemanticDiagram D.spec (R := R)),
    eqToHom (left_eq D e b x) ≫ (totalFunctor b.toRingHom).map
      ((edgeReadout (R := R) D.spec D.shape D.same D.original e).obj x).of.hom =
      ((edgeReadout (R := S) D.spec D.shape D.same D.original e).obj
        ((indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b).obj x)).of.hom ≫
        eqToHom (right_eq D e b x) :=
  fun x => edgeEquality D.spec D.shape D.same b x e

end SHIGURE.Transport.Constraint
