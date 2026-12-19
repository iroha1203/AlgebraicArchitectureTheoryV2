import Formal.SHIGURE.Part5.Transport.IntertwiningPins

/-!
# 構成14.10c　許容記録の固定名と保持値

共有する入力・出力と固定宣言では各名前に属する全ベクトルを、保持パラメータでは
記録上の指定値を比較する。いずれも頂点での階数の同定を通して定義8.5の条件と照合する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
namespace Intertwining

/-- 比較の作用を両端の座標で表したとき、指定された二点の対応を両方向に読み替える。 -/
private theorem marked_iff {X Y X' Y' : Type u} {a : X → Y} {g : X' → Y'}
    {e : X ≃ X'} {d : Y ≃ Y'} {p : X} {q : Y} {p' : X'} {q' : Y'}
    (h : a = d.symm ∘ g ∘ e) (hp : e p = p') (hq : d q = q') :
    a p = q ↔ g p' = q' := by
  rw [h, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq, hp, hq]

/-- 定義8.5の候補を意味図式に送ると、各係数代数で保持値の全成分がそのまま残る。 -/
theorem originalPointEquiv_valueAt {I : Type u} (P : I → PolynomialDiagramSpec k)
    (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
    (i : I) (c : CandidateDiagram (P i) R) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) (p : ParameterNames (P i) Q (same i) v) :
    originalPointEquiv (P i) Q (same i) K c.toSemantic v
      (valueAt (P i) Q (same i) c.data v K p) =
      parameterNamePoint (P := P) (Q := Q) (same := same) i c.toSemantic K v p := by
  have shapeEq := same i
  cases shapeEq
  rcases p with ⟨p, hp⟩
  subst v
  rfl

variable {D : Input k} (x y : Record D R)
  (f : Label D R ((normal D R).symm x).val.index ((normal D R).symm y).val.index)
  (g : ∀ v : D.shape.Vertex, totalAtShape (D.spec x.1) D.shape (D.same x.1) x.2.toSemantic v ⟶
    totalAtShape (D.spec y.1) D.shape (D.same y.1) y.2.toSemantic v)
  (hg : ∀ (v : D.shape.Vertex) (K : Type u) [CommRing K] [Algebra R K],
    act f v K = (originalPointEquiv (D.spec y.1) D.shape (D.same y.1) K y.2.toSemantic v).symm ∘
      PolynomialIndexedPoints.map K (g v) ∘
        originalPointEquiv (D.spec x.1) D.shape (D.same x.1) K x.2.toSemantic v)

include hg in
/-- 頂点射が比較行列を表すとき、任意の宣言名に対する `Pins` は定義8.5での
全ベクトルの保存に一致する。共有入力・共有出力・固定宣言に共通の判定である。 -/
theorem pins_iff {N : D.Index → D.shape.Vertex → Type u}
    {pos : (a : D.Index) → (v : D.shape.Vertex) → N a v →
      (theory D a v).obj.signature.SortType}
    (A : OriginalNameIndex D.spec D.shape D.same D.original.theory N pos) :
    Pins f A ↔ ∀ (K : Type u) [CommRing K] [Algebra R K] (v : D.shape.Vertex)
      (p : ((A.toRankedLabels D.original.rank_map v).vectors K).obj x.1),
      PolynomialIndexedPoints.map K (g v)
        ((A.toStatePins D.original.rank_map (R := R)).point x.1 x.2.toSemantic K v p) =
      (A.toStatePins D.original.rank_map (R := R)).point y.1 y.2.toSemantic K v
        (((A.toRankedLabels D.original.rank_map v).vectors K).map f.arrow p) := by
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine forall_congr' fun v => forall_congr' fun p => ?_
  let q := ((A.toRankedLabels D.original.rank_map v).vectors K).map f.arrow p
  exact marked_iff (hg v K)
    (originalPointEquiv_apply (D.spec x.1) D.shape (D.same x.1) K x.2.toSemantic v
      (pos x.1 v p.1) p.2)
    (originalPointEquiv_apply (D.spec y.1) D.shape (D.same y.1) K y.2.toSemantic v
      (pos y.1 v q.1) q.2)

include hg in
/-- 頂点射が比較行列を表すとき、`Forward.parameter` の等式は定義8.5の
比較が同じ名前の対応で実際の保持値を送る条件に一致する。 -/
theorem parameter_iff :
    (∀ (K : Type u) [CommRing K] [Algebra R K] (v : D.shape.Vertex)
      (p : ParameterNames (D.spec x.1) D.shape (D.same x.1) v),
      act f v K (value ((normal D R).symm x).val v K p) =
        value ((normal D R).symm y).val v K (D.original.parameter.map f.arrow v p)) ↔
    ∀ (K : Type u) [CommRing K] [Algebra R K] (v : D.shape.Vertex)
      (p : ParameterNames (D.spec x.1) D.shape (D.same x.1) v),
      PolynomialIndexedPoints.map K (g v)
        (parameterNamePoint (P := D.spec) (Q := D.shape) (same := D.same) x.1 x.2.toSemantic K v p) =
      parameterNamePoint (P := D.spec) (Q := D.shape) (same := D.same) y.1 y.2.toSemantic K v
        (D.original.parameter.map f.arrow v p) := by
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine forall_congr' fun v => forall_congr' fun p => ?_
  exact marked_iff (hg v K)
    (originalPointEquiv_valueAt D.spec D.shape D.same x.1 x.2 K v p)
    (originalPointEquiv_valueAt D.spec D.shape D.same y.1 y.2 K v
      (D.original.parameter.map f.arrow v p))

end Intertwining
end SHIGURE.Transport.Constraint
