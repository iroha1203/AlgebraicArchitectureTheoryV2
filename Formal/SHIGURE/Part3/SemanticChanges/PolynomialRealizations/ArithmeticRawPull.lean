import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheoryLaw

/-! # Pulling back primitive values without extending omitted Laws

The replacement terms of the chosen representative are total. For
polynomial equations we can evaluate them on arbitrary structures.
This auxiliary construction carries no claim of satisfying a theory.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open RealizationFamilies

variable {k : Type u} {S T : Theory.{u}} [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Partial] [IsEmpty S.signature.Rel]
  (i : Interpretation S T)

/-- Evaluate the chosen primitive terms with no model hypothesis on the target. -/
def rawPull (B : Structure T.signature) : Structure S.signature where
  carrier t := B.carrier (i.onSort t)
  total f x := (i.translation.operation (.total f)).totalValue B (x.mapSorts i.onSort)
  quantity q x := (i.translation.operation (.quantity q)).totalValue B (x.mapSorts i.onSort)
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

variable {B : Structure T.signature} (M : CarrierArithmetic k B)

/-- Proposition 7.9(4) arithmetic helper. Pull back zero, addition and scaling along the
representative's sort map before checking translated equations. -/
def rawArithmetic : CarrierArithmetic k (rawPull i B) where
  zero s := M.zero (i.onSort s)
  add s := M.add (i.onSort s)
  scale s := M.scale (i.onSort s)

variable {Γ : List S.signature.SortType} {s : S.signature.SortType}

/-- Substitution on the actual interpretation commutes with all six Chapter 6 operations. -/
theorem raw_value (x : Assignment (fun t => B.carrier (i.onSort t)) Γ)
    (p : PolynomialTerm k S.signature Γ s) :
    M.value (x.mapSorts i.onSort) (translateArithmetic i p) =
      (rawArithmetic i M).value x p := by
  induction p with
  | var v => exact Assignment.mapSorts_apply i.onSort x v
  | zero t => rfl
  | add a b ia ib =>
    rw [translateArithmetic, CarrierArithmetic.value, ia, ib]
    rfl
  | smul r a ia =>
    rw [translateArithmetic, CarrierArithmetic.value, ia]
    rfl
  | total f a ih =>
    rw [translateArithmetic, CarrierArithmetic.value_substitute, CarrierArithmetic.value_ofTotalTerm,
      CarrierArithmetic.value]
    apply congrArg (Term.totalValue (i.translation.operation (.total f)) B)
    apply Assignment.ext_mapSorts i.onSort
    intro t v
    simp only [Var.reindex_mapSorts, Assignment.mapSorts_apply]
    exact ih ⟨t, v⟩
  | quantity q a ih =>
    rw [translateArithmetic, CarrierArithmetic.value_substitute, CarrierArithmetic.value_ofTotalTerm,
      CarrierArithmetic.value]
    apply congrArg (Term.totalValue (i.translation.operation (.quantity q)) B)
    apply Assignment.ext_mapSorts i.onSort
    intro t v
    simp only [Var.reindex_mapSorts, Assignment.mapSorts_apply]
    exact ih ⟨t, v⟩

/-- The translated Law and the Law on the actual pullback quantify over the same inputs. -/
theorem raw_satisfies (L : PolynomialLaw k S.signature Γ s) :
    M.Satisfies (translateArithmeticLaw i L) ↔ (rawArithmetic i M).Satisfies L := by
  have values (x : Assignment (fun t => B.carrier (i.onSort t)) Γ) :
      M.value (x.mapSorts i.onSort) (translateArithmeticLaw i L).left =
        M.value (x.mapSorts i.onSort) (translateArithmeticLaw i L).right ↔
      (rawArithmetic i M).value x L.left = (rawArithmetic i M).value x L.right := by
    simp only [translateArithmeticLaw_left, translateArithmeticLaw_right,
      raw_value i M]
  constructor
  · exact fun t x => (values x).mp (t _)
  · intro t y
    let x : Assignment (fun u => B.carrier (i.onSort u)) Γ := ⟨fun v => y (v.mapSorts i.onSort)⟩
    have e : x.mapSorts i.onSort = y := by
      apply Assignment.ext_mapSorts i.onSort
      intro u v
      exact Assignment.mapSorts_apply i.onSort x v
    rw [← e]
    exact (values x).mpr (t x)

end SHIGURE.PolynomialRealizations.ArithmeticSupport
