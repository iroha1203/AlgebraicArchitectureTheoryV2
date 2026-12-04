import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Complete typed-name reducts on independent actual models

Chapter 1's four primitive families are interpreted on Bool. The selected
partial operation is defined exactly at false, and returns false there.

## Implementation notes

The source has one primitive of each kind and the ambient vocabulary has two.
Selecting the false name tests the arity transports without identifying the two
ambient meanings. The prescribed source structure is written independently of
restriction. Empty vocabularies and empty carriers use actual empty-Law models.
-/

namespace SHIGURE.NameOnlyFullExamples

/-- One unary primitive of every kind on one sort, for the full-data example. -/
def fixedSignature : Signature.{0} where
  SortType := Unit
  Total := Unit
  totalArity _ := ⟨[()], ()⟩
  Rel := Unit
  relInputs _ := [()]
  Partial := Unit
  partialArity _ := ⟨[()], ()⟩
  Quantity := Unit
  quantityArity _ := ⟨[()], ()⟩

/-- Two separately interpreted names of every unary primitive kind. -/
def ambientSignature : Signature.{0} where
  SortType := Unit
  Total := Bool
  totalArity _ := ⟨[()], ()⟩
  Rel := Bool
  relInputs _ := [()]
  Partial := Bool
  partialArity _ := ⟨[()], ()⟩
  Quantity := Bool
  quantityArity _ := ⟨[()], ()⟩

/-- The source selects the false ambient name in every primitive family. -/
def names : SignatureNames fixedSignature ambientSignature where
  onSort := id
  onTotal _ := false
  onRel _ := false
  onPartial _ := false
  onQuantity _ := false
  totalArity _ := rfl
  relInputs _ := rfl
  partialArity _ := rfl
  quantityArity _ := rfl

/-- A unary tuple used to read both elements of the independently given carrier. -/
def tuple (b : Bool) : Assignment (fun _ : Unit => Bool) [()] :=
  Assignment.cons b Assignment.empty

/-- Independent ambient data; each partial domain is a proper singleton. -/
def ambientStructure : Structure ambientSignature where
  carrier _ := Bool
  total b xs := Bool.rec xs.head (!xs.head) b
  relation b := {xs | xs.head = b}
  partialDomain b := {xs | xs.head = b}
  partialValue b _ := b
  quantity b xs := Bool.rec (!xs.head) xs.head b

/-- The independent ambient structure as an actual empty-Law model. -/
def ambientModel : Model ambientSignature.emptyTheory := ambientStructure.emptyModel

/-- The prescribed source data, including its proper partial domain and value. -/
def fixedData : Structure fixedSignature where
  carrier _ := Bool
  total _ xs := xs.head
  relation _ := {xs | xs.head = false}
  partialDomain _ := {xs | xs.head = false}
  partialValue _ _ := false
  quantity _ xs := !xs.head

/-- The real model pullback along the nonidentity primitive-name selection. -/
noncomputable def actualPullback : Model fixedSignature.emptyTheory :=
  (names.toInterpretation (T := ambientSignature.emptyTheory)).pullback.obj ambientModel

/-- The complete actual pullback agrees with independently prescribed source data. -/
theorem actualPullback_obj_eq : actualPullback.obj = fixedData := by
  rw [actualPullback, SignatureNames.toInterpretation_pullback_obj_restrict]
  exact Structure.ext rfl (heq_of_eq rfl) (heq_of_eq rfl)
    (heq_of_eq rfl) (heq_of_eq rfl) (heq_of_eq rfl)

/-- Reading the selected total primitive retains the unary input. -/
theorem actualPullback_total (b : Bool) : actualPullback.obj.total () (tuple b) = b := by
  have h : HEq actualPullback.obj.total fixedData.total := by rw [actualPullback_obj_eq]
  rw [eq_of_heq h]
  rfl

/-- The selected relation contains false and excludes true in the actual pullback. -/
theorem actualPullback_relation :
    tuple false ∈ actualPullback.obj.relation () ∧
      tuple true ∉ actualPullback.obj.relation () := by
  have h : HEq actualPullback.obj.relation fixedData.relation := by rw [actualPullback_obj_eq]
  rw [eq_of_heq h]
  exact ⟨rfl, fun h => Bool.noConfusion h⟩

/-- The actual partial domain contains false and excludes true. -/
theorem actualPullback_partialDomain :
    tuple false ∈ actualPullback.obj.partialDomain () ∧
      tuple true ∉ actualPullback.obj.partialDomain () := by
  have h : HEq actualPullback.obj.partialDomain fixedData.partialDomain := by
    rw [actualPullback_obj_eq]
  rw [eq_of_heq h]
  exact ⟨rfl, fun h => Bool.noConfusion h⟩

/-- The selected quantity negates either input in the actual pullback. -/
theorem actualPullback_quantity (b : Bool) :
    actualPullback.obj.quantity () (tuple b) = !b := by
  have h : HEq actualPullback.obj.quantity fixedData.quantity := by rw [actualPullback_obj_eq]
  rw [eq_of_heq h]
  rfl

/-- Every actual partial value on the selected domain is the prescribed false value. -/
theorem actualPullback_partialValue (xs : actualPullback.obj.partialDomain ()) :
    actualPullback.obj.partialValue () xs = false := by
  have h : ∀ (p : fixedSignature.Partial) (ys : actualPullback.obj.partialDomain p),
      HEq (actualPullback.obj.partialValue p ys) false := by
    rw [actualPullback_obj_eq]
    intro p ys
    rfl
  exact eq_of_heq (h () xs)

/-- The false input supplies an actual domain witness with actual value false. -/
theorem actualPullback_partialValue_false :
    actualPullback.obj.partialValue ()
      ⟨tuple false, actualPullback_partialDomain.1⟩ = false :=
  actualPullback_partialValue _

/-- A signature with no sorts and no primitive names. -/
def emptySignature : Signature.{0} where
  SortType := PEmpty
  Total := PEmpty
  totalArity := fun x => PEmpty.elim x
  Rel := PEmpty
  relInputs := fun x => PEmpty.elim x
  Partial := PEmpty
  partialArity := fun x => PEmpty.elim x
  Quantity := PEmpty
  quantityArity := fun x => PEmpty.elim x

/-- Independent structure on the completely empty vocabulary. -/
def emptyStructure : Structure emptySignature where
  carrier := fun x => PEmpty.elim x
  total := fun x => PEmpty.elim x
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The completely empty vocabulary has an actual model. -/
def emptyModel : Model emptySignature.emptyTheory := emptyStructure.emptyModel

/-- The actual empty-vocabulary pullback recovers the original structure. -/
theorem empty_pullback :
    (((SignatureNames.identity emptySignature).toInterpretation
      (T := emptySignature.emptyTheory)).pullback.obj emptyModel).obj = emptyStructure := by
  rw [SignatureNames.toInterpretation_pullback_obj_restrict]
  refine Structure.ext ?_ (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext s; exact PEmpty.elim s
  · funext f; exact PEmpty.elim f
  · funext r; exact PEmpty.elim r
  · funext p; exact PEmpty.elim p
  · exact Function.hfunext (by rfl) (fun p _ _ => PEmpty.elim p)
  · funext q; exact PEmpty.elim q

/-- One sort without primitive names permits its carrier to be empty. -/
def emptyCarrierSignature : Signature.{0} where
  SortType := Unit
  Total := PEmpty
  totalArity := fun x => PEmpty.elim x
  Rel := PEmpty
  relInputs := fun x => PEmpty.elim x
  Partial := PEmpty
  partialArity := fun x => PEmpty.elim x
  Quantity := PEmpty
  quantityArity := fun x => PEmpty.elim x

/-- Independent actual structure with an empty carrier. -/
def emptyCarrierStructure : Structure emptyCarrierSignature where
  carrier _ := Empty
  total := fun x => PEmpty.elim x
  relation := fun x => PEmpty.elim x
  partialDomain := fun x => PEmpty.elim x
  partialValue := fun x => PEmpty.elim x
  quantity := fun x => PEmpty.elim x

/-- The empty carrier satisfies the empty family of required Laws. -/
def emptyCarrierModel : Model emptyCarrierSignature.emptyTheory :=
  emptyCarrierStructure.emptyModel

/-- The actual empty-carrier pullback retains the whole original structure. -/
theorem emptyCarrier_pullback :
    (((SignatureNames.identity emptyCarrierSignature).toInterpretation
      (T := emptyCarrierSignature.emptyTheory)).pullback.obj emptyCarrierModel).obj =
      emptyCarrierStructure := by
  rw [SignatureNames.toInterpretation_pullback_obj_restrict]
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext f; exact PEmpty.elim f
  · funext r; exact PEmpty.elim r
  · funext p; exact PEmpty.elim p
  · exact Function.hfunext (by rfl) (fun p _ _ => PEmpty.elim p)
  · funext q; exact PEmpty.elim q

end SHIGURE.NameOnlyFullExamples
