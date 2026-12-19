import Formal.SHIGURE.Part5.Transport.ReductTerms

/-!
# 構成14.10c　原始構造の名前の制限と引数

## Implementation notes

第3部 FinitePolynomialDiagramSupportedContexts の内部補題の位置の計算を用いる。
公開されている Law の真偽の同値より前に、未検査の構造で評価のグラフを取り出す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext
namespace Reduct


/-- 先頭変数の位置は末尾の型に依存しない。 -/
private theorem castVar_here {S : Type u} {Γ Δ : List S} (same : Γ = Δ) (s : S) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons s) same))
      (Var.here : Var (s :: Γ) s) = Var.here := by
  cases same
  rfl

/-- 末尾からの包含は文脈の同定と可換。 -/
private theorem castVar_there {S : Type u} {Γ Δ : List S} (same : Γ = Δ)
    (s : S) {t : S} (i : Var Γ t) :
    cast (congrArg (fun ctx => Var ctx t) (congrArg (List.cons s) same)) (Var.there i) =
      Var.there (cast (congrArg (fun ctx => Var ctx t) same) i) := by
  cases same
  rfl

variable {Q : PrimitivePresentation.{u}} {U : DeclarationContext Q}

/-- 保持された型から証明を忘れると元の型列に戻る。 -/
private theorem selectedContext_val (Γ : List Q.signature.SortType)
    (kept : Declaration.sorts Γ ⊆ U.declarations) :
    (Selected.context Γ kept).map Subtype.val = Γ :=
  Selected.map_context (U := U) Γ kept

/-- 繰り返し現れる変数も含めて元の位置に戻る。 -/
private theorem selectVar_mapSorts {Γ : List Q.signature.SortType}
    {s : Q.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations) (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx s) (selectedContext_val (U := U) Γ kept))
      ((Selected.selectVar kept i).mapSorts Subtype.val) = i := by
  induction i with
  | here =>
    exact castVar_here (selectedContext_val (U := U) _ _) _
  | @there Γ s t i ih =>
    change cast (congrArg (fun ctx => Var ctx s)
      (congrArg (List.cons t) (selectedContext_val (U := U) Γ _)))
        (Var.there ((Selected.selectVar _ i).mapSorts Subtype.val)) = Var.there i
    rw [castVar_there (selectedContext_val (U := U) Γ ((tailSortsSubset t Γ).trans kept))]
    exact congrArg Var.there (ih _)

/-- 引数列の全ての値が保持される。 -/
private theorem selectedAssignment_mapSorts {X : Q.signature.SortType → Type u}
    {Γ : List Q.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations)
    (xs : Assignment X Γ) :
    cast (congrArg (Assignment X) (selectedContext_val (U := U) Γ kept))
      ((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).mapSorts Subtype.val) = xs := by
  apply Assignment.ext
  intro s i
  rw [Assignment.cast_context_apply (selectedContext_val (U := U) Γ kept)]
  have atPosition := congrArg
    (cast (congrArg (fun ctx => Var ctx s) (selectedContext_val (U := U) Γ kept).symm))
    (selectVar_mapSorts kept i)
  have position :
      cast (congrArg (fun ctx => Var ctx s) (selectedContext_val (U := U) Γ kept).symm) i =
        (Selected.selectVar kept i).mapSorts Subtype.val := by
    simpa only [cast_cast, cast_eq] using atPosition.symm
  rw [position, Assignment.mapSorts_apply, Selected.selectAssignment_selectVar]
  rfl

/-- 引数列の型の読み替え。 -/
private theorem assignmentNdrecCore {S : Type u} (X : S → Type u)
    {Γ Δ : List S} (same : Γ = Δ) (xs : Assignment X Γ) :
    (same ▸ xs : Assignment X Δ) = cast (congrArg (Assignment X) same) xs := by
  cases same
  rfl

/-- sort の変更は文脈の同定と可換。 -/
private theorem mapSortsCastContextCore {S T : Type u} (f : S → T) (X : T → Type u)
    {Γ Δ : List S} (same : Γ = Δ) (xs : Assignment (X ∘ f) Γ) :
    (cast (congrArg (Assignment (X ∘ f)) same) xs).mapSorts f =
      cast (congrArg (Assignment X) (congrArg (List.map f) same)) (xs.mapSorts f) := by
  cases same
  rfl

/-- Law を仮定しない構造での引数列と原始グラフの照合。 -/
theorem selectedNames_matches [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    (A : Structure Q.signature) :
    Selected.EvaluationMatches (RestrictedEvaluation.restrict U A)
      ((Selected.names U).restrict A) (fun s _ => Equiv.refl (A.carrier s)) where
  relation r := isEmptyElim r
  domain p := isEmptyElim p
  graph op kept xs x := by
    let inputs := operationInputs op kept
    have args := selectedAssignment_mapSorts (U := U) inputs xs
    rw [SignatureNames.restrict_graph_iff,
      Selected.selectArgs_eq_inputs_cast, Selected.selectResult_eq_output_cast,
      assignmentNdrecCore A.carrier]
    rw [mapSortsCastContextCore (Selected.names U).onSort A.carrier
        (Selected.operation_selectedInputs (keep := kept) rfl).symm,
      cast_cast, cast_cast]
    cases op <;>
      change A.Graph _ (cast (congrArg (Assignment A.carrier)
        (selectedContext_val (U := U) _ inputs))
          ((Selected.selectAssignment (fun s _ => Equiv.refl (A.carrier s)) inputs xs).mapSorts Subtype.val))
        x ↔ A.Graph _ xs x <;>
      rw [args]

end Reduct
end SHIGURE.Transport.Constraint
