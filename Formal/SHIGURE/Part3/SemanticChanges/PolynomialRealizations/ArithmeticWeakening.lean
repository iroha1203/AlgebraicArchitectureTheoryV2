import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMatches
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticRawPull
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Restricting arithmetic agreement along a declaration inclusion

The interpretation of Setting 7.1 reindexes each named primitive by its
ordered profile. Comparing the two assignments at each original position
preserves repeated sorts and also handles empty profiles.
-/

universe u
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open RealizationFamilies SemanticChanges DeclarationContext Selected

variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- The assignment in the smaller context reads each position of the larger
selection via the input transport of the actual name inclusion. -/
private theorem map_selection (h : U ≤ V) {X : P.signature.SortType → Type u}
    {Y : SortName V → Type u} (e : CarrierEquiv V X Y)
    {Γ : List P.signature.SortType} (keep : Declaration.sorts Γ ⊆ U.declarations)
    (x : Assignment X Γ) :
    (selectAssignment (fun s hs => e s (h hs)) keep x).mapSorts (namesOfLE h).onSort =
      cast (congrArg (Assignment Y) (namesOfLE_context h Γ keep).symm)
        (selectAssignment e (keep.trans h) x) := by
  apply Assignment.ext_mapSorts (namesOfLE h).onSort
  intro s i
  obtain ⟨j, rfl⟩ : ∃ j : Var Γ s.val, selectVar keep j = i :=
    ⟨ambientVar keep i, selectVar_ambientVar keep i⟩
  rw [Assignment.mapSorts_apply, Assignment.cast_context_apply (namesOfLE_context h Γ keep).symm]
  change selectAssignment (Y := fun s => Y ((namesOfLE h).onSort s)) (fun t ht => e t (h ht)) keep x (selectVar keep j) =
    selectAssignment e (keep.trans h) x (Renaming.castContext (namesOfLE_context h Γ keep)
      ((selectVar keep j).mapSorts (namesOfLE h).onSort))
  rw [namesOfLE_selectVar, selectAssignment_selectVar, selectAssignment_selectVar]
  rfl

/-- Evaluation of a named replacement in a total signature cancels the
inverse input transport when its output sort is retained. -/
private theorem reindexed_value {K : Signature.{u}} [IsEmpty K.Partial]
    (B : Structure K) (op : Operation K) {Γ : List K.SortType}
    (shape : op.arity = ⟨Γ, op.arity.output⟩)
    (x : Assignment B.carrier Γ) (y : Assignment B.carrier op.arity.inputs)
    (agree : x = cast (congrArg (Assignment B.carrier) (congrArg Arity.inputs shape)) y) :
    (Term.reindexedApp op shape (fun i => .var i)).totalValue B x =
      (Term.app op (fun i => .var i)).totalValue B y := by
  have inputs : op.arity.inputs = Γ := congrArg Arity.inputs shape
  subst Γ
  subst x
  rfl

/-- Agreement over the larger selection restricts along the context arrow of
Setting 7.1 on arbitrary structures in the polynomial signature. -/
theorem Matches.weaken {k : Type u} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    {A : Structure P.signature} {B : Structure (signature V)}
    {M : CarrierArithmetic k A} {N : CarrierArithmetic k B}
    {e : CarrierEquiv V A.carrier B.carrier} (m : Matches (U := V) M N e) (h : U ≤ V) :
    Matches (U := U) M (rawArithmetic (SetTheory.contextInterpretation h) N)
      (fun s hs => e s (h hs)) where
  total f hf x := by
    let keep := operationInputs (U := U) (.total f) (Declaration.ofOperation_total_mem f hf)
    refine (m.total f (h hf) x).trans ?_
    exact (reindexed_value B (.total ⟨f, h hf⟩) ((namesOfLE h).totalArity ⟨f, hf⟩).symm
      _ _ (map_selection h e keep x)).symm
  quantity q hq x := by
    let keep := operationInputs (U := U) (.quantity q) (Declaration.ofOperation_quantity_mem q hq)
    refine (m.quantity q (h hq) x).trans ?_
    exact (reindexed_value B (.quantity ⟨q, h hq⟩) ((namesOfLE h).quantityArity ⟨q, hq⟩).symm
      _ _ (map_selection h e keep x)).symm
  zero s hs := m.zero s (h hs)
  add s hs := m.add s (h hs)
  scale s hs := m.scale s (h hs)

end SHIGURE.PolynomialRealizations.ArithmeticSupport
