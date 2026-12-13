import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMatches
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextRestriction

/-! # Evaluation of retained replacement terms

An interpretation may bind intermediate values in its Part I terms. Selection
extends the assignment by the corresponding value at each such binding.
-/

universe u
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open RealizationFamilies DeclarationContext Selected

variable {k : Type u} {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Partial]
  {U : DeclarationContext P} {A : Structure P.signature} {B : Structure (signature U)}
  {M : CarrierArithmetic k A} {N : CarrierArithmetic k B}
  {e : CarrierEquiv U A.carrier B.carrier}

/-- Evaluating a supported Part I term commutes with the retained carrier equivalences. -/
theorem Matches.totalValue (m : Matches M N e) {Γ : List P.signature.SortType}
    {s : P.signature.SortType} (p : Term P.signature Γ s)
    (ctx : Declaration.sorts Γ ⊆ U.declarations) (hs : Declaration.sort s ∈ U.declarations)
    (hp : Selected.termReferences p ⊆ U.declarations) (x : Assignment A.carrier Γ) :
    e s hs (p.totalValue A x) =
      (Selected.selectTerm p ctx hs hp).totalValue B (selectAssignment e ctx x) := by
  revert ctx hs hp x
  induction p with
  | var i =>
    intro ctx hs hp x
    exact (selectAssignment_selectVar e ctx x i).symm
  | app op args ih =>
    intro ctx hs hp x
    have refs := (termReferences_app op args).ge.trans hp
    have keep := refs (Or.inl (Set.mem_singleton (Declaration.ofOperation op)))
    let inputs := operationInputs op keep
    cases op with
    | partialOp p => exact False.elim (isEmptyElim p)
    | total f =>
      refine (m.total f keep ⟨fun i => (args i).totalValue A x⟩).trans ?_
      apply congrArg (B.total ⟨f, keep⟩)
      apply Assignment.ext
      intro t i
      let j := ambientVar inputs i
      exact ih j ctx t.property (fun _ hd => refs (Or.inr ⟨_, j, hd⟩)) x
    | quantity q =>
      refine (m.quantity q keep ⟨fun i => (args i).totalValue A x⟩).trans ?_
      apply congrArg (B.quantity ⟨q, keep⟩)
      apply Assignment.ext
      intro t i
      let j := ambientVar inputs i
      exact ih j ctx t.property (fun _ hd => refs (Or.inr ⟨_, j, hd⟩)) x
  | @letBind Γ a s init body hi hb =>
    intro ctx hs hp x
    have refs := (termReferences_letBind init body).ge.trans hp
    have ha := refs (Or.inl (Set.mem_singleton (Declaration.sort a)))
    have h := hb (Declaration.sorts_cons_subset ha ctx) hs
      (fun _ hd => refs (Or.inr (Or.inr hd))) (Assignment.cons (init.totalValue A x) x)
    rw [selectAssignment_cons e ha ctx, hi ctx ha (fun _ hd => refs (Or.inr (Or.inl hd))) x] at h
    exact h

end SHIGURE.PolynomialRealizations.ArithmeticSupport
