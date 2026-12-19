import Formal.SHIGURE.Part5.Transport.ReductOperations
import Formal.SHIGURE.Part5.Transport.ReductArguments

/-!
# 構成14.10c　未検査の原始構造の制限

## Implementation notes

第3部の ambientNativePreserves の全域演算と量の議論を構造上で直接行う。
Law を外した状態でも引数と結果の保持には元のグラフの評価だけで足りる。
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
variable [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- 保持された原始全域演算の値。 -/
private theorem ambientSelected_total (A : Structure P.signature)
    (f : P.signature.Total) (kept : Declaration.total f ∈ U.declarations)
    (xs : Assignment A.carrier (P.signature.totalArity f).inputs) :
    ((Selected.names U).restrict A).total ⟨f, kept⟩
      (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.total f)
        (Declaration.ofOperation_total_mem f kept) xs) = A.total f xs := by
  have graph := ((selectedNames_matches (U := U) A).graph (.total f)
    (Declaration.ofOperation_total_mem f kept) xs (A.total f xs)).2
      ((A.graph_total_iff f xs _).2 rfl)
  simpa only [Selected.operation_total, Structure.graph_total_iff,
    Selected.selectResult_total, Equiv.refl_apply] using graph

/-- 保持された量の値。 -/
private theorem ambientSelected_quantity (A : Structure P.signature)
    (q : P.signature.Quantity) (kept : Declaration.quantity q ∈ U.declarations)
    (xs : Assignment A.carrier (P.signature.quantityArity q).inputs) :
    ((Selected.names U).restrict A).quantity ⟨q, kept⟩
      (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.quantity q)
        (Declaration.ofOperation_quantity_mem q kept) xs) = A.quantity q xs := by
  have graph := ((selectedNames_matches (U := U) A).graph (.quantity q)
    (Declaration.ofOperation_quantity_mem q kept) xs (A.quantity q xs)).2
      ((A.graph_quantity_iff q xs _).2 rfl)
  have result : Selected.selectResult (U := U) (X := A.carrier)
      (Y := fun s : Selected.SortName U => A.carrier s.val) (fun s _ => Equiv.refl (A.carrier s))
      (.quantity q) (Declaration.ofOperation_quantity_mem q kept) (A.quantity q xs) =
        A.quantity q xs := rfl
  simpa only [Selected.operation_quantity, Structure.graph_quantity_iff, result] using graph

/-- 支持が指定する項を同じ引数の上で評価する。値の同定は担体の等式を通す。 -/
private theorem raw_graphs (support : RepresentativeSupported I U V)
    (A : Structure P.signature) (B : Structure Q.signature)
    (m : ∀ s, A.carrier s → B.carrier (I.onSort s))
    (original :
      (∀ f xs, (I.translation.operation (.total f)).Evaluates B
        ((xs.map m).mapSorts I.onSort) (m _ (A.total f xs))) ∧
      (∀ q xs, (I.translation.operation (.quantity q)).Evaluates B
        ((xs.map m).mapSorts I.onSort) (m _ (A.quantity q xs))))
    (A' : Structure (Selected.signature U)) (B' : Structure (Selected.signature V))
    (a : A' = (Selected.names U).restrict A) (b : B' = (Selected.names V).restrict B) :
    let l : ∀ s, A'.carrier s → B'.carrier (support.onSort s) := fun s x =>
      cast (congrArg (fun T => T.carrier (support.onSort s)) b.symm)
        (m s.val (cast (congrArg (fun T => T.carrier s) a) x))
    (∀ f xs, (support.translation.operation (.total f)).Evaluates B'
      ((xs.map l).mapSorts support.onSort) (l _ (A'.total f xs))) ∧
    (∀ q xs, (support.translation.operation (.quantity q)).Evaluates B'
      ((xs.map l).mapSorts support.onSort) (l _ (A'.quantity q xs))) := by
  subst A' B'
  constructor
  · intro f xs
    let kept := Declaration.ofOperation_total_mem f.val f.property
    obtain ⟨xs, rfl⟩ := (Selected.assignmentEquiv
      (fun s _ => Equiv.refl (A.carrier s)) (operationInputs (.total f.val) kept)).surjective xs
    change (support.operation (.total f.val) kept).Evaluates ((Selected.names V).restrict B)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (A.carrier s))
        (operationInputs (.total f.val) kept) xs).map
          (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort)
      (m _ (((Selected.names U).restrict A).total f
        (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.total f.val) kept xs)))
    have recover : ((Selected.names U).restrict A).total f
        (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.total f.val) kept xs) =
          A.total f.val xs := ambientSelected_total (U := U) A f.val f.property xs
    rw [recover]
    exact operation_evaluates support B m (.total f.val) kept xs
      (A.total f.val xs) (original.1 f.val xs)
  · intro q xs
    let kept := Declaration.ofOperation_quantity_mem q.val q.property
    obtain ⟨xs, rfl⟩ := (Selected.assignmentEquiv
      (fun s _ => Equiv.refl (A.carrier s)) (operationInputs (.quantity q.val) kept)).surjective xs
    change (support.operation (.quantity q.val) kept).Evaluates ((Selected.names V).restrict B)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (A.carrier s))
        (operationInputs (.quantity q.val) kept) xs).map
          (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort)
      (m _ (((Selected.names U).restrict A).quantity q
        (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.quantity q.val) kept xs)))
    have recover : ((Selected.names U).restrict A).quantity q
        (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.quantity q.val) kept xs) =
          A.quantity q.val xs := ambientSelected_quantity (U := U) A q.val q.property xs
    rw [recover]
    exact operation_evaluates support B m (.quantity q.val) kept xs
      (A.quantity q.val xs) (original.2 q.val xs)

variable {R : Type u} [CommRing R] {m : P.signature.SortType → ℕ} {n : Q.signature.SortType → ℕ}

/-- Law を課さない全代数上の原始構造に対する宣言制限。 -/
theorem restrict_preserves (support : RepresentativeSupported I U V)
    {A : NaturalStructure R P.signature m} {B : NaturalStructure R Q.signature n}
    {H : NaturalLinearStateFamily R I.onSort m n} (h : StructureLinearPreservesAll I A B H) :
    StructureLinearPreservesAll support.restrictedInterpretation (A.restrict (Selected.names U))
      (B.restrict (Selected.names V)) (ambientSelectedLinearFamily support H) := by
  intro K _ _
  exact raw_graphs support (A.toStructure K) (B.toStructure K) (H.app K) (h K) _ _
    (A.toStructure_restrict (Selected.names U) K) (B.toStructure_restrict (Selected.names V) K)

end Reduct
end SHIGURE.Transport.Constraint
