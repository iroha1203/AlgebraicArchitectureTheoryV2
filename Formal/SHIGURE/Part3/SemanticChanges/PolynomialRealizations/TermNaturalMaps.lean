import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureCoefficientReadout

/-! # Polynomial extraction from the actual Part I term evaluator

The syntax is Part I `Term`, including `letBind`. Each term is first evaluated
on every coefficient algebra using the independently given primitive natural
operations. Its polynomial is then extracted at the typed generic input.
-/

universe u

namespace SHIGURE.StructureMap

/-- A structure-preserving map transports the original total term evaluator. -/
theorem totalValue_map {sig : Signature.{u}} [IsEmpty sig.Partial]
    {A B : Structure sig} (h : StructureMap A B)
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (xs : Assignment A.carrier Γ) :
    h.onSort s (t.totalValue A xs) = t.totalValue B (xs.map h.onSort) :=
  Term.evaluates_unique B t (xs.map h.onSort)
    (h.evaluates_map t xs _ (Term.evaluates_totalValue A t xs))
    (Term.evaluates_totalValue B t (xs.map h.onSort))

end SHIGURE.StructureMap

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}
  {Γ : List sig.SortType} {s : sig.SortType}

/-- The actual semantic value of a typed term, independently on every algebra. -/
def NaturalStructure.termMap (A : NaturalStructure R sig rank) (t : Term sig Γ s) :
    NaturalMap R (InputCoordinate rank Γ) (ULift.{u} (Fin (rank s))) where
  app S _ _ x j :=
    t.totalValue (A.toStructure S) ((assignmentCoordinatesEquiv rank S Γ).symm x) j.down
  naturality {S T} _ _ _ _ f x j := by
    have h := (A.structureMap f).totalValue_map t
      ((assignmentCoordinatesEquiv rank S Γ).symm x)
    exact congrFun h j.down

/-- Extract the term's coefficient polynomial using the original evaluator on generic inputs. -/
def NaturalStructure.termPolynomial (A : NaturalStructure R sig rank)
    (t : Term sig Γ s) (j : Fin (rank s)) : MvPolynomial (InputCoordinate rank Γ) R :=
  extract (A.termMap t) ⟨j⟩

/-- Evaluation of the extracted polynomial recovers every original typed term value. -/
theorem NaturalStructure.termPolynomial_aeval (A : NaturalStructure R sig rank)
    (t : Term sig Γ s) (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (rank s) → S) Γ) (j : Fin (rank s)) :
    aeval (assignmentCoordinatesEquiv rank S Γ xs) (A.termPolynomial t j) =
      t.totalValue (A.toStructure S) xs j := by
  have h := evaluate_extract_apply (A.termMap t) S (assignmentCoordinatesEquiv rank S Γ xs) ⟨j⟩
  simpa only [NaturalStructure.termMap, NaturalStructure.termPolynomial,
    Equiv.symm_apply_apply] using h

/-- The variable constructor retains both the original typed position and its coordinate. -/
@[simp] theorem NaturalStructure.termPolynomial_var (A : NaturalStructure R sig rank)
    (i : Var Γ s) (j : Fin (rank s)) :
    A.termPolynomial (.var i) j = X ⟨⟨s, i⟩, j⟩ := rfl

end SHIGURE.PolynomialRealizations
