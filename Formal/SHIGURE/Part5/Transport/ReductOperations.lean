import Formal.SHIGURE.Part5.Transport.ReductTerms

/-!
# 構成14.10c　支持を持つ原始操作のグラフ

## Implementation notes

第3部 FinitePolynomialDiagramSupportedContexts の ambientNativePreserves の位置の議論を、
Law をまだ仮定しない構造に適用する。変数と代入の順序を先に合わせ、項の評価を制限する。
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

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}

/-- 変数位置の支持により、引数列全体への写像は制限と交換する。 -/
private theorem selectedMappedAssignment
    (support : RepresentativeSupported I U V)
    {X : P.signature.SortType → Type u} {Y : Q.signature.SortType → Type u}
    (m : ∀ s, X s → Y (I.onSort s))
    {Γ : List P.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations)
    (xs : Assignment X Γ) :
    cast (congrArg (Assignment (fun s : Selected.SortName V => Y s.val)) (support.context_map Γ kept))
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort) =
      Selected.selectAssignment (X := Y) (Y := fun s : Selected.SortName V => Y s.val)
        (fun s _ => Equiv.refl (Y s)) (support.mapSortsSupported kept)
        ((xs.map m).mapSorts I.onSort) := by
  apply Assignment.ext
  intro t index
  obtain ⟨j, rfl⟩ : ∃ j : Var (Γ.map I.onSort) t.val,
      Selected.selectVar (support.mapSortsSupported kept) j = index :=
    ⟨Selected.ambientVar (support.mapSortsSupported kept) index,
      Selected.selectVar_ambientVar _ index⟩
  refine Var.forall_mapSorts I.onSort (P := fun {s} j =>
    (cast (congrArg (Assignment (fun s : Selected.SortName V => Y s.val)) (support.context_map Γ kept))
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort))
      (Selected.selectVar (support.mapSortsSupported kept) j) =
    (Selected.selectAssignment (X := Y) (Y := fun s : Selected.SortName V => Y s.val)
        (fun s _ => Equiv.refl (Y s)) (support.mapSortsSupported kept)
      ((xs.map m).mapSorts I.onSort)) (Selected.selectVar (support.mapSortsSupported kept) j)) ?_ j
  intro s i
  rw [Assignment.cast_context_apply (support.context_map Γ kept)]
  have position := support.mapSorts_selectVar kept i
  have inverse := congrArg (cast (congrArg
    (fun ctx => Var ctx (support.onSort ⟨s, varKept kept i⟩)) (support.context_map Γ kept).symm)) position
  have inversePosition :
      cast (congrArg (fun ctx => Var ctx (support.onSort ⟨s, varKept kept i⟩))
        (support.context_map Γ kept).symm)
          (Selected.selectVar (support.mapSortsSupported kept) (i.mapSorts I.onSort)) =
      (Selected.selectVar kept i).mapSorts support.onSort := by
    simpa only [cast_cast, cast_eq] using inverse.symm
  rw [inversePosition, Assignment.mapSorts_apply, Assignment.map_apply,
    Selected.selectAssignment_selectVar, Selected.selectAssignment_selectVar,
    Assignment.mapSorts_apply, Assignment.map_apply]
  rfl

/-- 入力文脈の同定は項の評価を保つ。 -/
private theorem termCastEvaluates {sig : Signature.{u}} {Γ Δ : List sig.SortType}
    {s : sig.SortType} (same : Γ = Δ) (t : Term sig Γ s) (A : Structure sig)
    (xs : Assignment A.carrier Γ) (y : A.carrier s) :
    (t.castContext same).Evaluates A (cast (congrArg (Assignment A.carrier) same) xs) y ↔
      t.Evaluates A xs y := by
  cases same
  rfl

variable [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- 実際の項に対する評価を、支持が与える制限された項に移す。 -/
theorem operation_evaluates
    (support : RepresentativeSupported I U V)
    {X : P.signature.SortType → Type u} (B : Structure Q.signature)
    (m : ∀ s, X s → B.carrier (I.onSort s))
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (xs : Assignment X op.arity.inputs) (y : X op.arity.output)
    (original : (I.translation.operation op).Evaluates B ((xs.map m).mapSorts I.onSort) (m _ y)) :
    (support.operation op kept).Evaluates ((Selected.names V).restrict B)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) (operationInputs op kept) xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort) (m _ y) := by
  have selected := (ambientSelectedTerm_evaluates_iff (U := V) B (I.translation.operation op)
    (support.mapSortsSupported (operationInputs op kept))
    (support.sorts op.arity.output (operationOutput op kept))
    (support.operationReferences op kept) (support.operations op kept)
    ((xs.map m).mapSorts I.onSort) (m _ y)).2 original
  rw [← support.operation_recover op kept,
    ← selectedMappedAssignment support m (operationInputs op kept) xs] at selected
  exact (termCastEvaluates (support.context_map op.arity.inputs (operationInputs op kept))
    (support.operation op kept) ((Selected.names V).restrict B) _ (m _ y)).1 selected

end Reduct
end SHIGURE.Transport.Constraint
