import Formal.SHIGURE.Part3.ConstrainedChanges.ConditionalChangePseudofunctor

/-! # The one-point observation on a conditional family

## Implementation notes

The observation takes every fixed identification to the same
point. Its unit and composition follow in the discrete target.
-/

universe v u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

/-- Construction 8.8. The constant observation with one possible
value is natural over any base of coefficients or contexts. -/
def onePointObservation {B : Type*} [Category* B]
    (C : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) :
    FamilyComparison C (terminalGroupoidFamily (B := B)) where
  app X := (Functor.const (C.obj ⟨X⟩)).obj (Discrete.mk PUnit.unit)
  naturality _ := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    change (_ : Discrete.mk PUnit.unit ⟶ Discrete.mk PUnit.unit) = _
    exact Subsingleton.elim _ _)
  unit := by
    intros
    change (_ : Discrete.mk PUnit.unit ⟶ Discrete.mk PUnit.unit) = _
    exact Subsingleton.elim _ _
  composition := by
    intros
    change (_ : Discrete.mk PUnit.unit ⟶ Discrete.mk PUnit.unit) = _
    exact Subsingleton.elim _ _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
