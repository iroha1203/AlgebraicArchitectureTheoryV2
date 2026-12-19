import Formal.SHIGURE.Part5.Transport.IntertwiningGraph

/-!
# 構成14.10c　許容部分での頂点の比較

## Implementation notes

Law を満たす両端では原始構造の保存式から実際の引き戻しへの射を作れる。
全体圏の射の基底を指定された翻訳に固定し、各係数代数で全ベクトルへの作用を読む。
両端の図式形を独立に変えてから共通の頂点に適用する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R : Type u} [CommRing k] [CommRing R]
open PolynomialTotalTerminals
namespace Intertwining

/-- 構成14.10c の頂点比較の補題。両端のモデルと翻訳の代表から、
原始構造の保存と、同じ全ベクトル写像を与える全体圏の射の存在を同定する。 -/
private theorem graph_iff_exists_totalHom {T W : PolynomialTheory.{u}}
    {m : T.obj.signature.SortType → ℕ} {n : W.obj.signature.SortType → ℕ}
    (A : NaturalModel R T.obj m) (B : NaturalModel R W.obj n)
    (i : Interpretation T.obj W.obj) (a : T ⟶ W) (h : Theory.ofInterpretation i = a.hom)
    (p : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (Σ s, Fin (m s) → K) → Σ s, Fin (n s) → K) :
    Graph (T := T) (W := W) i A.val B.val p ↔
      ∃ g : (⟨T, ⟨m, A⟩⟩ : TotalCategory (polynomialTotalSemantics R)) ⟶ ⟨W, ⟨n, B⟩⟩,
        g.base = a ∧ ∀ (K : Type u) [CommRing K] [Algebra R K],
          p K = PolynomialIndexedPoints.map K g := by
  have ha : a = ObjectProperty.homMk (Theory.ofInterpretation i) :=
    ObjectProperty.hom_ext _ h.symm
  subst a
  constructor
  · rintro ⟨H, hp, he⟩
    let f := naturalChangeHomEquiv i A B
      ⟨H, (structureLinearPreservesAll_models_iff i A B H).mp hp⟩
    refine ⟨⟨ObjectProperty.homMk (Theory.ofInterpretation i), f⟩, rfl, ?_⟩
    intro K _ _
    funext ⟨s, x⟩
    exact (he K s x).trans (PolynomialIndexedPoints.map_representative K
      (T := T) (U := W) ⟨m, A⟩ ⟨n, B⟩ i f s x).symm
  · rintro ⟨⟨b, f⟩, hb, he⟩
    change b = ObjectProperty.homMk (Theory.ofInterpretation i) at hb
    subst b
    let H := (naturalChangeHomEquiv i A B).symm f
    refine ⟨H.val, (structureLinearPreservesAll_models_iff i A B H.val).mpr H.property, ?_⟩
    intro K _ _ s x
    exact (congrFun (he K) ⟨s, x⟩).trans (PolynomialIndexedPoints.map_representative K
      (T := T) (U := W) ⟨m, A⟩ ⟨n, B⟩ i f s x)

variable [Algebra k R]

/-- 頂点比較の補題。定義8.5 の係数条件を満たす二つの候補について、
両端をそれぞれ指定した図式形に移し、元の階数の座標で全体圏の作用を読む。 -/
private theorem graphAt_iff_exists_totalHom {P P' : PolynomialDiagramSpec k}
    {Q Q' : FiniteDiagramPresentation.{u}} (e : P.shape = Q) (e' : P'.shape = Q')
    (x : CandidateDiagram P R) (y : CandidateDiagram P' R) (v : Q.Vertex) (w : Q'.Vertex)
    (i : Interpretation (theoryAtShape P Q e v).obj (theoryAtShape P' Q' e' w).obj)
    (a : theoryAtShape P Q e v ⟶ theoryAtShape P' Q' e' w)
    (h : Theory.ofInterpretation i = a.hom)
    (p : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (Σ s, Fin (rankAtShape P Q e v s) → K) → Σ s, Fin (rankAtShape P' Q' e' w s) → K) :
    Graph (T := theoryAtShape P Q e v) (W := theoryAtShape P' Q' e' w)
      i (structureAt P Q e x.data v) (structureAt P' Q' e' y.data w) p ↔
      ∃ g : totalAtShape P Q e x.toSemantic v ⟶ totalAtShape P' Q' e' y.toSemantic w,
        g.base = a ∧ ∀ (K : Type u) [CommRing K] [Algebra R K],
          p K = (originalPointEquiv P' Q' e' K y.toSemantic w).symm ∘
            PolynomialIndexedPoints.map K g ∘ originalPointEquiv P Q e K x.toSemantic v := by
  cases e
  cases e'
  exact graph_iff_exists_totalHom (T := diagramPolynomialTheory P v)
    (W := diagramPolynomialTheory P' w) (x.model v) (y.model w) i a h p

/-- 構成14.10c の許容部分での頂点比較。定義8.5 の二記録間で原始操作と量を
保存する条件は、指定した翻訳を覆い、比較行列と同じ作用を持つ射の存在に等しい。 -/
theorem graph_iff_exists_vertexHom {D : Input k} (t : Terms D) (x y : Record D R)
    (f : Label D R ((normal D R).symm x).val.index ((normal D R).symm y).val.index)
    (v : D.shape.Vertex) :
    Graph (T := theory D x.1 v) (W := theory D y.1 v) (t.term f.arrow v)
      (vertex ((normal D R).symm x).val v) (vertex ((normal D R).symm y).val v) (act f v) ↔
      ∃ g : totalAtShape (D.spec x.1) D.shape (D.same x.1) x.2.toSemantic v ⟶
          totalAtShape (D.spec y.1) D.shape (D.same y.1) y.2.toSemantic v,
        g.base = D.original.theory.map f.arrow v ∧
        ∀ (K : Type u) [CommRing K] [Algebra R K],
          act f v K = (originalPointEquiv (D.spec y.1) D.shape (D.same y.1) K y.2.toSemantic v).symm ∘
            PolynomialIndexedPoints.map K g ∘
              originalPointEquiv (D.spec x.1) D.shape (D.same x.1) K x.2.toSemantic v :=
  graphAt_iff_exists_totalHom (P := D.spec x.1) (P' := D.spec y.1)
    (D.same x.1) (D.same y.1) x.2 y.2 v v (t.term f.arrow v)
    (D.original.theory.map f.arrow v) (t.represents f.arrow v) (act f v)

end Intertwining
end SHIGURE.Transport.Constraint
