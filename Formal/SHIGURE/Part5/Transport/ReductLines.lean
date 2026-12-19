import Formal.SHIGURE.Part5.Transport.ReductTerms
import Formal.SHIGURE.Part5.Transport.IntertwiningCollapse

/-!
# 構成14.10c　二つの一次元担体と一つの逆元欄

## Implementation notes

固定した単元は定数1なので、追加の条件は全ての行列の作用で不変である。
二つの sort のうち一つを除く。残る sort には一つのベクトルを記録する。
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
open PolynomialSupportedTerminals.OmittedLawQuotient
namespace Lines


/-- 二つの独立な sort。 -/
def symbols : Signature.{0} where
  SortType := Bool
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity f := nomatch f
  quantityArity q := nomatch q
  relInputs r := nomatch r
  partialArity p := nomatch p

/-- 各担体の階数は1。追加等式はなく、単元の逆元を一つ記録する。 -/
def two : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := symbols
  sortFinite _ := inferInstanceAs (Finite Bool)
  totalFinite _ := inferInstanceAs (Finite Empty)
  quantityFinite _ := inferInstanceAs (Finite Empty)
  relationEmpty _ := inferInstanceAs (IsEmpty Empty)
  partialEmpty _ := inferInstanceAs (IsEmpty Empty)
  LawName _ := Empty
  lawFinite _ := inferInstance
  equation _ l := nomatch l
  rank _ _ := 1
  degree _ := ⟨(fun f => nomatch f), (fun q => nomatch q)⟩
  interpretation e := nomatch e.2.2
  relationTyping r := nomatch r
  sharedSorts e := nomatch e.2.2
  sharedRanks e := nomatch e.2.2
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex b := nomatch b
  fixedSignature b := nomatch b
  fixedNames b := nomatch b
  fixedRank b := nomatch b
  fixedRanks b := nomatch b
  fixedData b := nomatch b
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark b := nomatch b
  Parameter := Unit
  parameterFinite := inferInstance
  parameterVertex _ := Vertex.point
  parameterSort _ := true
  EquationName := Empty
  equationFinite := inferInstance
  UnitName := Unit
  unitFinite := inferInstance
  extraEquation n := nomatch n
  unitValue _ := 1

/-- パラメータを持つ sort だけを残す。 -/
def keepOne (v : two.shape.Vertex) : DeclarationContext (diagramPresentation two v) where
  declarations := {Declaration.sort true}
  closed := by
    intro a h
    change a = Declaration.sort true at h
    subst a
    exact Set.empty_subset _

/-- 全ての平行な型付き経路は空語であり、保持した sort を自分自身に送る。 -/
theorem path_closed : (diagramPathChoices two (defaultDiagramPathTrees two)).Closed
    (fun v => keepOne v) := by
  constructor
  · intro i j f
    cases f with
    | cons _ e => exact nomatch e
    | nil =>
      exact {
        sorts _ h := h
        operations op := by cases op with
          | total f => exact nomatch f
          | quantity q => exact nomatch q
          | partialOp p => exact nomatch p
        relations r := nomatch r
        domains p := nomatch p
        total f := nomatch f
        quantity q := nomatch q
        partialDefined p := nomatch p
        definedPartial p := nomatch p
        preserves l := nomatch l.val }
  · intro i
    exact {
      operation op := by cases op with
        | total f => exact nomatch f
        | quantity q => exact nomatch q
        | partialOp p => exact nomatch p
      relation r := nomatch r
      partialDomain p := nomatch p }
  · intro i j k f g
    exact {
      operation op := by cases op with
        | total f => exact nomatch f
        | quantity q => exact nomatch q
        | partialOp p => exact nomatch p
      relation r := nomatch r
      partialDomain p := nomatch p }
  all_goals intro r; exact nomatch r

/-- 実際の経路の導出と翻訳の入力から真の宣言制限を構成する。 -/
def plan : Plan (single two) where
  atIndex _ := {
    names := keepOne
    trees := defaultDiagramPathTrees two
    closed := path_closed
    sorts f := nomatch f
    totals f := nomatch f
    quantities f := nomatch f
    extra i := nomatch i
    units i := by
      change (↑(1 : MvPolynomial two.Coordinate ℤ).vars : Set two.Coordinate) ⊆ _
      simp }
  support := constantIndexedContextInput two _ (defaultDiagramPathTrees two) keepOne path_closed

end Lines

end Reduct
end SHIGURE.Transport.Constraint
