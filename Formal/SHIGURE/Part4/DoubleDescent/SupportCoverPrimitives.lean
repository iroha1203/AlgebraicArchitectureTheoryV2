import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverReferences

/-!
# Primitive supports on one patch (Setting 10.1)

For a retained name, Definition 3.3 supplies a patch and Definition 3.1
closes that patch under all references. The patch may vary with the name.
The formulas and registered writings below use the original signature.
-/

namespace SHIGURE.SupportCover
open DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (cover : DeclarationCover U)

/-- Setting 10.1 for named declarations. Every cover from Definition 3.3
keeps the entire dependency closure of each retained name together. -/
theorem together_declarations :
    Together cover (fun d : U.declarations => (closure {d.val}).declarations) := by
  intro d
  obtain ⟨i, hi⟩ := cover.covers d.property
  exact ⟨i, le_iff.mp (closure_le_iff.mpr (Set.singleton_subset_iff.mpr hi))⟩

/-- Setting 10.1 for Laws. The patch containing a Law also contains the
original input sorts, even unused ones, both formulas, every registered
coefficient writing and the proof references of a derived Law. -/
theorem exists_law_piece {name : P.laws.LawName}
    (kept : Declaration.law name ∈ U.declarations) :
    ∃ i, Declaration.namedLawContext (P := P) name ≤ cover.piece i ∧
      Declaration.sorts (P.laws.statement name).context ⊆ (cover.piece i).declarations ∧
      Declaration.lawContext (P.laws.statement name) ≤ cover.piece i ∧
      (∀ e, P.coefficientWriting name = some e →
        closure (Declaration.coefficientWritingSupport (P := P) e) ≤ cover.piece i) ∧
      ∀ role : P.laws.role name = .derived,
        closure (Declaration.derivation (P.derived name role)) ≤ cover.piece i := by
  obtain ⟨i, hi⟩ := together_declarations cover ⟨.law name, kept⟩
  have mem : Declaration.law name ∈ (cover.piece i).declarations :=
    hi (subset_closure _ (Set.mem_singleton _))
  have body := Declaration.lawBody_subset_of_mem mem
  refine ⟨i, le_iff.mpr hi, (Declaration.sorts_subset_lawBody _).trans body,
    (Declaration.lawContext_le_iff _).mpr body, ?_, ?_⟩
  · intro e registered
    exact closure_le_iff.mpr (Declaration.coefficientWritingSupport_subset_of_mem mem registered)
  · intro role
    exact closure_le_iff.mpr
      ((Declaration.derivation_subset_dependsOn name role).trans ((cover.piece i).closed mem))

/-- The arity part of Definition 3.1 provides one patch for a retained
operation and all of its carriers in Setting 10.1. -/
theorem exists_operation_piece (op : Operation P.signature)
    (kept : Declaration.ofOperation op ∈ U.declarations) :
    ∃ i, Declaration.ofOperation op ∈ (cover.piece i).declarations ∧
      Declaration.sorts op.arity.inputs ⊆ (cover.piece i).declarations ∧
      Declaration.sort op.arity.output ∈ (cover.piece i).declarations := by
  obtain ⟨i, hi⟩ := cover.covers kept
  have arity := (Declaration.operationSorts_subset_dependsOn (P := P) op).trans
    ((cover.piece i).closed hi)
  refine ⟨i, hi, ?_, arity (Declaration.sort_mem_sorts List.mem_cons_self)⟩
  rintro _ ⟨s, hs, rfl⟩
  exact arity (Declaration.sort_mem_sorts (List.mem_cons_of_mem _ hs))

/-- Setting 10.1 for a retained quantity. Its totality sequent, including
the output quantified in the graph, can be read on the same patch. -/
theorem exists_quantity_piece {q : P.signature.Quantity}
    (kept : Declaration.quantity q ∈ U.declarations) :
    ∃ i, Declaration.quantity q ∈ (cover.piece i).declarations ∧
      Declaration.sorts (P.signature.quantityArity q).inputs ⊆ (cover.piece i).declarations ∧
      Declaration.sort (P.signature.quantityArity q).output ∈ (cover.piece i).declarations ∧
      Declaration.lawContext (GraphAxiom.quantityTotality q).toLaw ≤ cover.piece i := by
  obtain ⟨i, hi, inputs, output⟩ := exists_operation_piece cover (.quantity q) kept
  refine ⟨i, hi, inputs, output, (Declaration.lawContext_le_iff _).mpr ?_⟩
  simp only [GraphAxiom.toLaw_quantityTotality, GraphAxiom.hasOutput_eq_ex_graph,
    Declaration.lawBody_eq, Declaration.formula_truth, Declaration.formula_ex,
    Declaration.formula_atom, Declaration.atomic_graph, Declaration.ofOperation_quantity,
    Set.union_empty, Set.union_subset_iff, Set.singleton_subset_iff]
  exact ⟨inputs, output, hi⟩

/-- Setting 10.1 for a retained partial operation. Its domain and graph
share one declaration by Definition 3.1. Any attached inclusion sort and
every one of its coordinate symbols are present on that same patch. -/
theorem exists_domain_piece {p : P.signature.Partial}
    (kept : Declaration.partialOp p ∈ U.declarations) :
    ∃ i, Declaration.partialOp p ∈ (cover.piece i).declarations ∧
      Declaration.lawContext (GraphAxiom.domainImpliesGraph p).toLaw ≤ cover.piece i ∧
      ∀ data : DomainInclusions p, P.domainInclusions p = some data →
        Declaration.sort data.domainSort ∈ (cover.piece i).declarations ∧
        ∀ {s} (x : Var (P.signature.partialArity p).inputs s),
          Declaration.ofOperation (data.symbol x).operation ∈ (cover.piece i).declarations := by
  obtain ⟨i, hi, inputs, output⟩ := exists_operation_piece cover (.partialOp p) kept
  have deps := (cover.piece i).closed hi
  refine ⟨i, hi, (Declaration.lawContext_le_iff _).mpr ?_, ?_⟩
  · simp only [GraphAxiom.toLaw_domainImpliesGraph, GraphAxiom.hasOutput_eq_ex_graph,
      Declaration.lawBody_eq, Declaration.formula_atom, Declaration.atomic_domain,
      Declaration.formula_ex, Declaration.atomic_graph, Declaration.ofOperation_partialOp,
      Set.union_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨inputs, hi⟩, output, hi⟩
  · intro data attached
    refine ⟨deps (Declaration.partial_domainSort_mem_dependsOn data attached), ?_⟩
    intro s x
    exact deps (Declaration.partial_domainSymbol_mem_dependsOn data attached x)

end SHIGURE.SupportCover
