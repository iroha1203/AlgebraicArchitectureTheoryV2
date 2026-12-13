import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMatches

/-! # Extending a selected arithmetic structure to the original signature

## Implementation notes

The carriers of Proposition 3.2 already give a singleton at each omitted sort.
An omitted primitive can still return a retained sort, so a singleton alone
does not provide its value. The zero of Definition 6.1 gives a default there
without a further inhabitance assumption. We extend the signature operations
only. No satisfaction of omitted Laws is required.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open DeclarationContext Selected
open scoped Classical

variable {k : Type u} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {B : Structure (signature U)} (N : CarrierArithmetic k B)

/-- Supply the zero of Definition 6.1 at retained sorts and the unique point elsewhere. -/
private def extendZero (s : P.signature.SortType) : extendedCarrier B s :=
  if h : Declaration.sort s ∈ U.declarations then
    (extendedEquiv B s h).symm (N.zero ⟨s, h⟩)
  else cast (extendedCarrier_omitted B s h).symm PUnit.unit

variable [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

/-- Transport the retained primitives along the carrier equivalences of Proposition 3.2.
In the polynomial signature, every other primitive can be taken constantly zero. -/
private def extendStructure : Structure P.signature where
  carrier := extendedCarrier B
  total f x :=
    if h : Declaration.total f ∈ U.declarations then
      let keep := Declaration.ofOperation_total_mem f h
      (extendedEquiv B _ (operationOutput (.total f) keep)).symm
        (B.total ⟨f, h⟩ (selectAssignment (extendedEquiv B) (operationInputs (.total f) keep) x))
    else extendZero N _
  quantity q x :=
    if h : Declaration.quantity q ∈ U.declarations then
      let keep := Declaration.ofOperation_quantity_mem q h
      (extendedEquiv B _ (operationOutput (.quantity q) keep)).symm
        (B.quantity ⟨q, h⟩ (selectAssignment (extendedEquiv B) (operationInputs (.quantity q) keep) x))
    else extendZero N _
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

/-- Transport the arithmetic of Definition 6.1, using the unique operations on omitted sorts. -/
private def extendArithmetic : CarrierArithmetic k (extendStructure N) where
  zero := extendZero N
  add s x y :=
    if h : Declaration.sort s ∈ U.declarations then
      let e := extendedEquiv B s h
      e.symm (N.add ⟨s, h⟩ (e x) (e y))
    else extendZero N s
  scale s c x :=
    if h : Declaration.sort s ∈ U.declarations then
      let e := extendedEquiv B s h
      e.symm (N.scale ⟨s, h⟩ c (e x))
    else extendZero N s

/-- Every arithmetic test on a selected polynomial signature admits an ambient test
to which `Matches.satisfies` applies for each equation supported in the context. -/
theorem exists_extension :
    ∃ (A : Structure P.signature) (M : CarrierArithmetic k A)
      (e : CarrierEquiv U A.carrier B.carrier), Matches M N e := by
  refine ⟨extendStructure N, extendArithmetic N, extendedEquiv B, ?_⟩
  constructor
  · intro f h x
    simp only [extendStructure, dif_pos h, Equiv.apply_symm_apply]
  · intro q h x
    simp only [extendStructure, dif_pos h, Equiv.apply_symm_apply]
  · intro s h
    simp only [extendArithmetic, extendZero, dif_pos h]
    exact (extendedEquiv B s h).apply_symm_apply _
  · intro s h x y
    simp only [extendArithmetic, dif_pos h]
    exact (extendedEquiv B s h).apply_symm_apply _
  · intro s h c x
    simp only [extendArithmetic, dif_pos h]
    exact (extendedEquiv B s h).apply_symm_apply _

end SHIGURE.PolynomialRealizations.ArithmeticSupport
