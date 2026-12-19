import Formal.SHIGURE.Part5.Transport.ConstraintEntries

/-!
# 構成14.10c　各型の独立な許容条件

## Implementation notes

任意の算術式とスカラーを中間値として許す。頂点を組み立てた段階では
指定次数と全残差を検査し、全体の記録には係数を取り出して組立条件を課す。
この検査は逆元も読む。生成候補を選ぶ必要はない。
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
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

open MvPolynomial

/-- 各頂点で課す原始次数と全ての Law の係数検査。 -/
def vertex (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v)) : Prop :=
  C.HasDegreeBounds (P.degree v) ∧
    ∀ l j m, coeff m (((P.equation v) l).residual C.toNatural j) = 0

omit [Algebra k R] [Algebra k S] in
/-- 代入で生じる残差も各係数に環射を適用したものになる。 -/
theorem vertex_map (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
    (C : CoefficientStructure R (P.signature v) (P.rank v)) (b : R →+* S)
    (h : vertex P v C) : vertex P v (C.map b) := by
  refine ⟨CoefficientStructure.HasDegreeBounds.map (P.degree v) h.1 b,?_⟩
  rw [CoefficientStructure.toNatural_map]
  intro l
  exact (P.equation v l).coefficients_zero_baseChange _ b (h.2 l)

/-- 翻訳を付ける前の各型の許容条件。 -/
def localQ (P : PolynomialDiagramSpec k) (R : Type u) [CommRing R] [Algebra k R] :
    AdmissibleData (wholeDiagramRules P R)
  | some (.inl ⟨v,none⟩) => {x | vertex P v x}
  | some (.inl ⟨_,some _⟩) => Set.univ
  | some (.inr _) => Set.univ
  | none => {x | DiagramAssemblyDefined P (diagramQuoteInputs P x)}

/-- 翻訳ごとの全体組立検査を最終出力にも課す。 -/
def admissible (R : Type u) [CommRing R] [Algebra k R] :
    AdmissibleData (data D R)
  | some ⟨i,t⟩ => localQ (D.spec i) R t
  | none => {x : IndexedDiagramCandidate D.spec R | x.2 ∈ localQ (D.spec x.1) R none}

/-- 組立済みの記録は全成分を読み直しても検査に通る。 -/
theorem checked (x : Record D R) :
    x ∈ admissible D R (indexedDiagramRuleShape D.spec).outputType :=
  diagramQuoteInputs_defined _ (show IndexedDiagramCandidate D.spec R from x).2

/-- 規則の全型で独立な条件が保たれる。 -/
theorem preserves (b : R →ₐ[k] S) (t : IndexedDiagramRuleType D.spec) :
    Set.MapsTo ((change D b).onData t) (admissible D R t) (admissible D S t) := by
  intro x h
  rcases t with _ | ⟨i,t⟩
  · exact checked D _
  rcases t with _ | (⟨v,_ | slot⟩ | _)
  · exact diagramQuoteInputs_defined (D.spec i) _
  · exact vertex_map (D.spec i) v x b.toRingHom h
  · exact Set.mem_univ _
  · exact Set.mem_univ _

end SHIGURE.Transport.Constraint
