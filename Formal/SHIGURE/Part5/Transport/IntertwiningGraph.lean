import Formal.SHIGURE.Part5.Transport.IntertwiningAction

/-!
# 構成14.10c　原始写像と可換する行列の判定

## Implementation notes

構造の Law に依存する商を使う前に、指定した項のグラフを全ての係数代数で比較する。
線形写像は全ベクトルで比較ラベルの作用に等しいことを要求する。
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
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining

/-- 共通図式形の頂点での、Law を仮定しない元の原始構造。 -/
def structureAt (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (e : P.shape = Q) (x : P.RawData R) (v : Q.Vertex) :
    NaturalStructure R (theoryAtShape P Q e v).obj.signature (rankAtShape P Q e v) := by
  cases e
  exact x.vertex v

/-- 指定された項による操作・量の保存と、線形写像の全成分の同定。 -/
def Graph {T W : PolynomialTheory.{u}} (t : Interpretation T.obj W.obj)
    {m : T.obj.signature.SortType → ℕ} {n : W.obj.signature.SortType → ℕ}
    (A : NaturalStructure R T.obj.signature m) (B : NaturalStructure R W.obj.signature n)
    (p : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (Σ s, Fin (m s) → K) → Σ s, Fin (n s) → K) : Prop :=
  ∃ H : NaturalLinearStateFamily R t.onSort m n, StructureLinearPreservesAll t A B H ∧
    ∀ (K : Type u) [CommRing K] [Algebra R K] s x,
      p K ⟨s,x⟩ = ⟨t.onSort s,H.app K s x⟩

variable {D : Input k}

/-- 記録の各頂点にある元の原始構造。 -/
abbrev vertex (x : Raw D R) (v : D.shape.Vertex) :=
  structureAt (D.spec x.index) D.shape (D.same x.index) x.data v

/-- 全頂点の演算と量について、同じ比較行列が指定された翻訳を実現する。 -/
def Primitive (t : Terms D) (x y : Raw D R) (f : Label D R x.index y.index) : Prop :=
  ∀ v, Graph (T := theory D x.index v) (W := theory D y.index v)
    (t.term f.arrow v) (vertex x v) (vertex y v) (act f v)

/-- 原始構造の任意の係数変更。 -/
theorem structureAt_map (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (e : P.shape = Q) (x : P.RawData R) (v : Q.Vertex) [Algebra k R] [Algebra k S]
    (b : R →ₐ[k] S) :
    structureAt P Q e (x.mapCoefficients b) v =
      (structureAt P Q e x v).baseChange b.toRingHom := by
  cases e
  exact x.mapCoefficients_vertex b v

/-- 係数変更後の任意の代数で、元の同じ項を評価する。 -/
theorem primitive_map [Algebra k R] [Algebra k S] (b : R →ₐ[k] S) {t : Terms D}
    {x y : Raw D R} {f : Label D R x.index y.index} (h : Primitive t x y f) :
    Primitive t (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) := by
  intro v
  obtain ⟨H,hp,he⟩ := h v
  refine ⟨H.semanticBaseChange b.toRingHom,?_,?_⟩
  · have ev (z : Raw D R) : vertex (rawMap D b z) v =
        (vertex z v).baseChange b.toRingHom :=
      structureAt_map _ _ _ _ _ b
    rw [ev, ev]
    intro K _ _
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    exact hp K
  · intro K _ _ s x
    letI : Algebra R K := Algebra.compHom K b.toRingHom
    exact (congrFun (act_map b.toRingHom f v K) _).trans (he K s x)


end Intertwining
end SHIGURE.Transport.Constraint
