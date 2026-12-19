import Formal.SHIGURE.Part5.Transport.ConstraintTensorDiagram

/-!
# 構成14.10c　テンソル記録の実行図式と比較の整合

## Implementation notes

始域と終域で翻訳の添字が異なる場合も扱うため、二つの図式形を独立に
移送する。各頂点で理論射と全代数上の行列の作用を比較する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- 構成14.10c の比較を頂点ごとに調べる補題。共通の階数で同じ作用を持ち、
同じ理論射を覆う二つの射は、図式形の移送に沿って可換する。 -/
private theorem vertex_square (P Q : PolynomialDiagramSpec k)
    (G H : FiniteDiagramPresentation.{u}) (h : P.shape = G) (l : Q.shape = H)
    (x : CandidateDiagram (spec P) R) (y : CandidateDiagram (spec Q) R)
    (v : G.Vertex) (w : H.Vertex)
    (f : totalAtShape (spec P) G h x.toSemantic v ⟶ totalAtShape (spec Q) H l y.toSemantic w)
    (g : totalAtShape P G h (forget x).toSemantic v ⟶ totalAtShape Q H l (forget y).toSemantic w)
    (base : f.base = g.base)
    (a : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (Σ s, Fin (rankAtShape P G h v s) → K) → Σ s, Fin (rankAtShape Q H l w s) → K)
    (left : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (originalPointEquiv (spec Q) H l K y.toSemantic w).symm ∘
        PolynomialIndexedPoints.map K f ∘ originalPointEquiv (spec P) G h K x.toSemantic v = a K)
    (right : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (originalPointEquiv Q H l K (forget y).toSemantic w).symm ∘
        PolynomialIndexedPoints.map K g ∘ originalPointEquiv P G h K (forget x).toSemantic v = a K) :
    HEq f g := by
  subst G
  subst H
  apply heq_of_eq
  apply PolynomialIndexedPoints.hom_ext base
  intro K _ _
  exact (left K).trans (right K).symm

open Intertwining
section
variable (D : Input k) {x y : Record D R}

/-- 比較行列を実現して得る各頂点での全体圏の射。 -/
private def vertexMap (g : x ⟶ y) (v : D.shape.Vertex) : node x v ⟶ node y v :=
  (g.toNative.vertexIso v).hom

/-- 翻訳添字から読んだ理論射は実現の基底となる。 -/
private theorem vertex_base (g : x ⟶ y) (v : D.shape.Vertex) :
    (vertexMap D g v).base = D.original.theory.map (normalLabel D g).arrow v :=
  g.toNative.vertex_base v

/-- 実現の全代数での作用をラベルから読む。 -/
private theorem vertex_points (g : x ⟶ y) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] :
    readHom (vertexMap D g v) K = act (normalLabel D g) v K :=
  (act_normal g v K).symm

/-- 実行図式上での比較を元の頂点に戻す。 -/
private theorem diagram_app (g : x ⟶ y) (v : D.shape.Execution) :
    ((diagrams D R).map ((realize D R).map g)).app v = vertexMap D g v.as := rfl

end

variable (D : Input k) {x y : Record (input D) R}

variable (g : x ⟶ y) (f : Tensor.underlying D x ⟶ Tensor.underlying D y)
    (h : normalLabel D f = labels D (normalLabel (input D) g))

include h in
/-- 翻訳の添字を忘れずに頂点の理論射を比較する。 -/
private theorem base_eq (v : D.shape.Vertex) :
    (vertexMap (input D) g v).base = (vertexMap D f v).base :=
  (vertex_base (input D) g v).trans ((congrArg (fun a : Label D R x.1 y.1 =>
    D.original.theory.map a.arrow v) h.symm).trans (vertex_base D f v).symm)

include h in
/-- 全代数での忘却後の作用をテンソル記録のラベルで表す。 -/
private theorem points_eq (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] :
    readHom (vertexMap D f v) K = act (labels D (normalLabel (input D) g)) v K :=
  (vertex_points D f v K).trans (congrArg (fun a : Label D R x.1 y.1 => act a v K) h)

include h in
/-- 記録の比較から得た意味図式の頂点同型はテンソル条件の忘却と可換する。 -/
private theorem vertex_natural (v : D.shape.Vertex)
    : HEq (vertexMap (input D) g v) (vertexMap D f v) :=
  vertex_square (D.spec x.1) (D.spec y.1) D.shape D.shape (D.same x.1) (D.same y.1)
    x.2 y.2 v v (vertexMap (input D) g v) (vertexMap D f v)
    (base_eq D g f h v) (act (labels D (normalLabel (input D) g)) v)
    (vertex_points (input D) g v) (points_eq D g f h v)

/-- 各成分で同定と可換する二つの自然変換の比較。 -/
private theorem compare_components {J C : Type*} [Category J] [Category C]
    {A B E F : J ⥤ C} (p : A = E) (q : B = F) (a : A ⟶ B) (b : E ⟶ F)
    (u : ∀ j, A.obj j ⟶ B.obj j) (t : ∀ j, E.obj j ⟶ F.obj j)
    (s : ∀ j, a.app j = u j) (r : ∀ j, b.app j = t j)
    (w : ∀ j, HEq (u j) (t j)) :
    a ≫ eqToHom q = eqToHom p ≫ b := by
  subst E
  subst F
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact NatTrans.ext (funext fun j => (s j).trans ((eq_of_heq (w j)).trans (r j).symm))

include h in
/-- ラベルの一致を図式上の正方形に移す。 -/
private theorem map_natural :
    (diagrams (input D) R).map ((realize (input D) R).map g) ≫
        eqToHom (diagram_underlying D y) =
      eqToHom (diagram_underlying D x) ≫ (diagrams D R).map ((realize D R).map f) :=
  compare_components (diagram_underlying D x) (diagram_underlying D y)
    ((diagrams (input D) R).map ((realize (input D) R).map g))
    ((diagrams D R).map ((realize D R).map f))
    (fun v => vertexMap (input D) g v.as) (fun v => vertexMap D f v.as)
    (diagram_app (input D) g) (diagram_app D f)
    (fun v => vertex_natural D g f h v.as)

/-- 忘却に沿う図式の一致は、全ての翻訳同型と基底変換に関して自然である。 -/
theorem diagram_underlying_naturality :
    (diagrams (input D) R).map ((realize (input D) R).map g) ≫
        eqToHom (diagram_underlying D y) =
      eqToHom (diagram_underlying D x) ≫
        (diagrams D R).map ((realize D R).map (forgetHom D g)) :=
  map_natural D g (forgetHom D g) (forget_label D g)

end SHIGURE.Transport.Constraint.Tensor
