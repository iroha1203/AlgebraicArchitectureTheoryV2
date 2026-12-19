import Formal.SHIGURE.Part5.Transport.ReductVertex
import Formal.SHIGURE.Part5.Transport.ReductPreserves

/-!
# 構成14.10c　原始構造の比較行列と制限された項

## Implementation notes

二つの図式の頂点を別々の図式形で表すことで、各側の型の同定を独立に消去する。
同じ項の評価を引き戻し、制限された線形族が第8章の行列の作用を持つことを確認する。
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

variable {P Q : PolynomialDiagramSpec k} (C : Selection P) (E : Selection Q)
  (F G : FiniteDiagramPresentation.{u}) (p : P.shape = F) (q : Q.shape = G)
  (v : F.Vertex) (w : G.Vertex)

local notation "a₀" => cast (congrArg FiniteDiagramPresentation.Vertex (Eq.symm p)) v
local notation "b₀" => cast (congrArg FiniteDiagramPresentation.Vertex (Eq.symm q)) w
local notation "keepLeft" => contextRankPointsForget P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units F p
local notation "keepRight" => contextRankPointsForget Q E.names E.trees E.closed E.sorts E.totals E.quantities E.extra E.units G q

omit [Algebra k R] in
/-- 二つの頂点での構造保存を、保持された sort と項に制限する。 -/
theorem graph_cut (x : P.RawData R) (y : Q.RawData R)
    (I : Interpretation (P.theory a₀) (Q.theory b₀))
    (support : RepresentativeSupported (crossDiagramInterpretation I) (C.names a₀) (E.names b₀))
    (l : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (Σ s, Fin (rankAtShape P F p v s) → K) → Σ s, Fin (rankAtShape Q G q w s) → K)
    (r : ∀ (K : Type u) [CommRing K] [Algebra R K],
      (Σ s, Fin (rankAtShape C.spec F p v s) → K) → Σ s, Fin (rankAtShape E.spec G q w s) → K)
    (sq : ∀ (K : Type u) [CommRing K] [Algebra R K] z, keepRight K w (r K z) = l K (keepLeft K v z))
    (inj : ∀ (K : Type u) [CommRing K] [Algebra R K], Function.Injective (keepRight K w))
    (h : Graph (T := theoryAtShape P F p v) (W := theoryAtShape Q G q w)
      (cast (congrArg₂ (fun A B : Theory.{u} => Interpretation A B)
        (originalTheoryAtShape_eq P F p v).symm (originalTheoryAtShape_eq Q G q w).symm) I)
      (structureAt P F p x v) (structureAt Q G q y w) l) :
    Graph (T := theoryAtShape C.spec F p v) (W := theoryAtShape E.spec G q w)
      (retype (supportedTheoryAtShape P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units F p v)
        (supportedTheoryAtShape Q E.names E.trees E.closed E.sorts E.totals E.quantities E.extra E.units G q w)
        (crossSelectedEquationInterpretation (C.names a₀) (E.names b₀)
          support.restrictedInterpretation))
      (structureAt C.spec F p (rawCut C x) v) (structureAt E.spec G q (rawCut E y) w) r := by
  cases p
  cases q
  obtain ⟨H,hH,e⟩ := h
  change Graph (T := contextSelectedPolynomialTheory (C.names v))
    (W := contextSelectedPolynomialTheory (E.names w))
    (crossSelectedEquationInterpretation (C.names v) (E.names w) support.restrictedInterpretation)
    ((rawCut C x).vertex v) ((rawCut E y).vertex w) r
  erw [vertex_cut,vertex_cut]
  refine ⟨ambientSelectedLinearFamily support H,?_,?_⟩
  · exact restrict_preserves support (A := x.vertex v) (B := y.vertex w) (H := H) hH
  · intro K _ _ s z
    apply inj K
    exact (sq K ⟨s,z⟩).trans (e K s.val z)


omit [Algebra k R] in
/-- 行列の作用を各頂点で照合し、同じ翻訳に沿う原始比較を得る。 -/
theorem primitive {D : Input k} (B : Plan D) {x y : Raw D R} {f : Label D R x.index y.index}
    (h : Primitive (original B) x y f) :
    Primitive (selected B) (rawSelect B x) (rawSelect B y) (labelSelect B f) := by
  intro z
  exact graph_cut (B.atIndex x.index) (B.atIndex y.index) D.shape D.shape (D.same x.index)
    (D.same y.index) z z x.data y.data
    (indexedOriginalRepresentative D.spec D.shape D.same D.original
      (fun i => (B.atIndex i).names) B.support f.arrow z)
    (B.support.supported.representative (⟨f.arrow,𝟙 (show Paths D.shape.Vertex from z)⟩ :
      (⟨x.index,z⟩ : D.Index × Paths D.shape.Vertex) ⟶ ⟨y.index,z⟩))
    (act f z) (act (labelSelect B f) z) (act_labelSelect B f z)
    (fun K _ _ => pointForget_injective B y.index z K) (h z)

end Reduct
end SHIGURE.Transport.Constraint
