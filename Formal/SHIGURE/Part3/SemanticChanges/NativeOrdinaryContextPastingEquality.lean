import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryContextState

/-! # Equality of the original state readouts along a commuting square

## Implementation notes

The two named propositions abbreviate heterogeneous equality for states in
the two actual dependent codomains. Keeping the state type abstract in
the generic rules reduced the specialized Transport and Agreement leaf
checks from 30.39s and 30.85s to 27.07s and 28.89s.

These are transport helpers for the dependent hom type. On a common hom
type they reduce to equality, whose failure is precisely distinct arrows.
The original non-flat example tests the substantive condition on real maps.
-/

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory Opposite

/-- Pointwise, the two original state readouts agree along a commuting square of whole functors. -/
theorem ordinaryContextState_pastings_eq {I : Type*} [Category I] {F K : Iᵒᵖ ⥤ Cat}
    {L M : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory K.toPseudoFunctor'}
    (square : L = M) {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y)
    {first : type_of% ((L.map H).fiber)} {second : type_of% ((M.map H).fiber)}
    (left : (L.map H).fiber = first) (right : (M.map H).fiber = second) :
    HEq first second :=
  (heq_of_eq left.symm).trans ((ordinaryTotal_eq_state square H).trans (heq_of_eq right))

/-- A state on the first path and the actual state on the second have the same value after transport. -/
def OrdinaryContextStateTransport {I : Type*} [Category I] {F K : Iᵒᵖ ⥤ Cat}
    (L M : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory K.toPseudoFunctor')
    {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y)
    (first : type_of% ((L.map H).fiber)) : Prop :=
  HEq first (M.map H).fiber

/-- Transport the readout of the first path to the actual state of the second. -/
theorem ordinaryContextState_pasting_left {I : Type*} [Category I] {F K : Iᵒᵖ ⥤ Cat}
    {L M : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory K.toPseudoFunctor'}
    (square : L = M) {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y)
    {first : type_of% ((L.map H).fiber)} (left : (L.map H).fiber = first) :
    OrdinaryContextStateTransport L M H first :=
  (heq_of_eq left.symm).trans (ordinaryTotal_eq_state square H)

/-- The two path-specific state values agree after the original endpoint transport. -/
def OrdinaryContextStatePastingAgreement {I : Type*} [Category I] {F K : Iᵒᵖ ⥤ Cat}
    (L M : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory K.toPseudoFunctor')
    {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y)
    (first : type_of% ((L.map H).fiber)) (last : type_of% ((M.map H).fiber)) : Prop :=
  HEq first last

/-- Read the comparison in the exact state formula of the second path. -/
theorem ordinaryContextState_pasting_right {I : Type*} [Category I] {F K : Iᵒᵖ ⥤ Cat}
    {L M : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory K.toPseudoFunctor'}
    {X Y : TotalCategory F.toPseudoFunctor'} {H : X ⟶ Y}
    {first : type_of% ((L.map H).fiber)} {last : type_of% ((M.map H).fiber)}
    (left : OrdinaryContextStateTransport L M H first) (right : (M.map H).fiber = last) :
    OrdinaryContextStatePastingAgreement L M H first last :=
  (show HEq first (M.map H).fiber from left).trans (heq_of_eq right)

end SHIGURE.SemanticChanges.NativeFixedReduct
