import Formal.SHIGURE.Part5.Transport.ConstraintVertex

/-!
# 構成14.10c　多項式記録から読み取った意味射の係数比較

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

/-- 変更亜群で係数変更と意味射の比較を構成する。
両端の自然性は各写像の頂点成分まで分解した形で受け取る。 -/
private def bridge {A B C E : Type*} [Category A] [Category B] [Category C] [Category E]
    (L : A ⥤ B) (F : C ⥤ E) (M : A ⥤ ChangeGroupoid C) (N : B ⥤ ChangeGroupoid E)
    (l : ∀ x, (N.obj (L.obj x)).of.left = F.obj (M.obj x).of.left)
    (r : ∀ x, (N.obj (L.obj x)).of.right = F.obj (M.obj x).of.right)
    (w : ∀ x, eqToHom (l x) ≫ F.map (M.obj x).of.hom = (N.obj (L.obj x)).of.hom ≫ eqToHom (r x))
    (hl : ∀ {x y} (a : x ⟶ y), (N.map (L.map a)).iso.hom.left ≫ eqToHom (l y) =
        eqToHom (l x) ≫ F.map (M.map a).iso.hom.left)
    (hr : ∀ {x y} (a : x ⟶ y), (N.map (L.map a)).iso.hom.right ≫ eqToHom (r y) =
        eqToHom (r x) ≫ F.map (M.map a).iso.hom.right) :
    L ⋙ N ≅ M ⋙ mapChanges F := by
  refine NatIso.ofComponents (fun x => Core.isoMk (Arrow.isoMk (eqToIso (l x)) (eqToIso (r x)) (w x))) ?_
  intro x y a
  apply Core.hom_ext
  apply Arrow.hom_ext
  · exact hl a
  · exact hr a

/-- 設定14.9(2) の意味射の比較。構成14.10c の係数変更を図式に施してから辺を
読む経路と、元の辺を全圏の関手で送る経路を頂点の係数比較で同定する。 -/
def edgeIso (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b ⋙
        edgeReadout (R := S) D.spec D.shape D.same D.original e ≅
      edgeReadout (R := R) D.spec D.shape D.same D.original e ⋙
        mapChanges (totalFunctor b.toRingHom) := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
  exact bridge (indexedSemanticCoefficientFunctor D.spec D.shape D.same D.original b)
    (totalFunctor b.toRingHom) (edgeReadout (R := R) D.spec D.shape D.same D.original e)
    (edgeReadout (R := S) D.spec D.shape D.same D.original e)
    (left_eq D e b)
    (right_eq D e b)
    (edge_square D e b)
    (@edge_left k R S _ _ _ _ _ D e b) (@edge_right k R S _ _ _ _ _ D e b)

/-- 設定14.9(2) の始域比較を `edgeIso` から読むと、始点の標準の係数比較になる。 -/
theorem edgeIso_hom_left (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ x : IndexedSemanticDiagram D.spec (R := R),
      ((edgeIso D e b).hom.app x).iso.hom.left =
        eqToHom (vertexEquality D.spec D.shape D.same b x e.1) := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
  intro x
  rfl

/-- 設定14.9(2) の終域比較を `edgeIso` から読むと、終点の標準の係数比較になる。 -/
theorem edgeIso_hom_right (e : D.shape.Edge) (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
    letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
    ∀ x : IndexedSemanticDiagram D.spec (R := R),
      ((edgeIso D e b).hom.app x).iso.hom.right =
        eqToHom (vertexEquality D.spec D.shape D.same b x e.2.1) := by
  letI := indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original
  letI := indexedSemanticGroupoid (R := S) D.spec D.shape D.same D.original
  intro x
  rfl

end SHIGURE.Transport.Constraint
