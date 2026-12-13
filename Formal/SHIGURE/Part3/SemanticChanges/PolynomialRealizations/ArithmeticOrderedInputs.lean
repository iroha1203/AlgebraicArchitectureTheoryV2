import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMatches
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticRawPull
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Actual ordered inputs of a supported arithmetic translation -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open DeclarationContext Selected SemanticChanges

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory} (h : SetTheory.RepresentativeSupported I U V)
  {A : Structure Q.signature} {B : Structure (signature V)}
  (e : CarrierEquiv V A.carrier B.carrier)

/-- Reindex the carrier equivalences by the original map on sort names. -/
def reindex : CarrierEquiv U (fun s => A.carrier (I.onSort s))
    (fun s => B.carrier (h.onSort s)) :=
  fun s hs => e _ (h.sorts s hs)

/-- Selection and translation read every position in the same order. -/
theorem assignment_map {Γ : List P.signature.SortType}
    (keep : Declaration.sorts Γ ⊆ U.declarations)
    (x : Assignment (fun s => A.carrier (I.onSort s)) Γ) :
    cast (congrArg (Assignment B.carrier) (h.context_map Γ keep).symm)
      (selectAssignment e (h.mapSortsSupported keep) (x.mapSorts I.onSort)) =
      (selectAssignment (reindex h e) keep x).mapSorts h.onSort := by
  apply Assignment.ext_mapSorts h.onSort
  intro s i
  have atVar {t : P.signature.SortType} (j : Var Γ t) :
      cast (congrArg (Assignment B.carrier) (h.context_map Γ keep).symm)
          (selectAssignment e (h.mapSortsSupported keep) (x.mapSorts I.onSort))
          ((selectVar keep j).mapSorts h.onSort) =
        (selectAssignment (reindex h e) keep x).mapSorts h.onSort
          ((selectVar keep j).mapSorts h.onSort) := by
    rw [Assignment.cast_context_apply (h.context_map Γ keep).symm, h.mapSorts_selectVar, selectAssignment_selectVar,
      Assignment.mapSorts_apply, Assignment.mapSorts_apply, selectAssignment_selectVar]
    rfl
  have v := atVar (ambientVar keep i)
  rw [selectVar_ambientVar] at v
  exact v

/-- Changing just the indexing list transfers the same total value. -/
theorem cast_value {sig : Signature.{u}} [IsEmpty sig.Partial] {Γ Δ : List sig.SortType}
    {s : sig.SortType} (t : Term sig Γ s) (p : Γ = Δ) (D : Structure sig)
    (x : Assignment D.carrier Δ) :
    (t.castContext p).totalValue D x =
      t.totalValue D (cast (congrArg (Assignment D.carrier) p.symm) x) := by
  cases p
  rfl

end SHIGURE.PolynomialRealizations.ArithmeticSupport
