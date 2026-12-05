import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStructure
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryEmptyExamples

/-! # Literal mixed structures with empty fixed data and empty carriers

Construction 7.5 is instantiated with the existing independently supplied
Bool, sort-free, and empty-carrier structures. The Bool instance reads a
nonidentity raw map from an actual added total symbol. The other instances
construct the actual mixed structure without choosing elements of carriers.

## Implementation notes

The empty fixed vocabulary admits the original endpoints using the existing
fixed-model construction. Carrier readout and added-symbol readout use the
literal mixed API directly; no complete endpoint-reduct theorem is needed.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedEmptyExamples

open CategoryTheory LiteralMixed

/-- The existing one-sort theory, with the independently specified empty fixed vocabulary. -/
def oneSortTheory : ClosedFixedTheory ClosedFixedTheoryEmptyExamples.emptySignature :=
  ClosedFixedTheoryEmptyExamples.withEmptyFixed NameOnlyFullExamples.emptyCarrierSignature.emptyTheory

/-- Its identity quotient arrow satisfies the empty fixed triangle by the existing construction. -/
def oneSortArrow : oneSortTheory ⟶ oneSortTheory :=
  ClosedFixedTheoryEmptyExamples.liftTheoryHom (𝟙 NameOnlyFullExamples.emptyCarrierSignature.emptyTheory)

/-- The existing Bool model supplies both actual endpoint structures. -/
def boolEndpoint : oneSortTheory.fixedModels ClosedFixedTheoryEmptyExamples.emptyData :=
  ClosedFixedTheoryEmptyExamples.wrapModel ClosedFixedTheoryEmptyExamples.boolModel

/-- The original sort is genuinely variable because the fixed vocabulary has no sorts. -/
def variableSort : VariableSort oneSortTheory :=
  ⟨(), by rintro ⟨k, _⟩; exact PEmpty.elim k⟩

/-- Independent raw data collapses both original Bool values, before any preservation Laws. -/
def boolMaps : VariableMaps oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint :=
  fun _ _ => false

/-- The actual mixed structure includes the two Bool endpoints and the additional constant map. -/
def boolMixed : Structure (signature oneSortTheory oneSortTheory oneSortArrow) :=
  assembleStructure oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint boolMaps

/-- Reading the left endpoint sort in the actual structure gives the original Bool carrier. -/
theorem boolMixed_left_carrier :
    boolMixed.carrier (leftSort oneSortTheory oneSortTheory ()) = Bool :=
  left_carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint ()

/-- Reading the other literal sort independently gives its original Bool carrier. -/
theorem boolMixed_right_carrier :
    boolMixed.carrier (rightSort oneSortTheory oneSortTheory ()) = Bool :=
  right_carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint ()

/-- The two nonfixed endpoint sorts remain distinct even when their carriers are equal. -/
theorem boolMixed_sorts_ne :
    leftSort oneSortTheory oneSortTheory () ≠ rightSort oneSortTheory oneSortTheory () := by
  change SharedPrimitiveNames.left _ _ variableSort.val ≠
    SharedPrimitiveNames.right _ _ variableSort.val
  rw [SharedPrimitiveNames.left_nonfixed _ _ variableSort,
    SharedPrimitiveNames.right_nonfixed _ _ variableSort]
  intro same
  have inner : (Sum.inl variableSort : VariableSort oneSortTheory ⊕ VariableSort oneSortTheory) =
      Sum.inr variableSort := Sum.inr.inj same
  exact Sum.inl_ne_inr inner

/-- An actual mixed input carrying true, formed using the public left-carrier equality. -/
def boolTrueInput : Assignment (carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint)
    [leftSort oneSortTheory oneSortTheory variableSort.val] :=
  Assignment.cons
    (cast (left_carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint variableSort.val).symm true)
    Assignment.empty

/-- The actual added total symbol reads the independently supplied constant false function. -/
theorem boolMixed_map_true :
    cast (right_carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
      (boolMixed.total (.inr variableSort) boolTrueInput) = false :=
  assembleStructure_map_readout oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData
    boolEndpoint boolEndpoint boolMaps variableSort boolTrueInput

/-- On the actual true input the added symbol has a different value from identity. -/
theorem boolMixed_map_true_ne_true :
    cast (right_carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
      (boolMixed.total (.inr variableSort) boolTrueInput) ≠ true := by
  rw [boolMixed_map_true]
  intro h
  exact Bool.noConfusion h

/-- The complete sort-free theory uses the same existing empty fixed vocabulary. -/
def noSortTheory : ClosedFixedTheory ClosedFixedTheoryEmptyExamples.emptySignature :=
  ClosedFixedTheoryEmptyExamples.withEmptyFixed ClosedFixedTheoryEmptyExamples.emptySignature.emptyTheory

/-- The original identity arrow is lifted with no extra preservation input. -/
def noSortArrow : noSortTheory ⟶ noSortTheory :=
  ClosedFixedTheoryEmptyExamples.liftTheoryHom (𝟙 ClosedFixedTheoryEmptyExamples.emptySignature.emptyTheory)

/-- The independently given sort-free structure provides an actual endpoint model. -/
def noSortEndpoint : noSortTheory.fixedModels ClosedFixedTheoryEmptyExamples.emptyData :=
  ClosedFixedTheoryEmptyExamples.wrapModel ClosedFixedTheoryEmptyExamples.emptyData.emptyModel

/-- The raw map family over the empty original sort family is constructed by elimination. -/
def noSortMaps : VariableMaps noSortArrow ClosedFixedTheoryEmptyExamples.emptyData noSortEndpoint noSortEndpoint :=
  fun s => PEmpty.elim s.val

/-- The generic literal construction also produces the entire actual sort-free mixed structure. -/
def noSortMixed : Structure (signature noSortTheory noSortTheory noSortArrow) :=
  assembleStructure noSortArrow ClosedFixedTheoryEmptyExamples.emptyData noSortEndpoint noSortEndpoint noSortMaps

/-- Every literal mixed sort in this instance would come from an empty original sort family. -/
theorem noSortMixed_sort_isEmpty : IsEmpty (signature noSortTheory noSortTheory noSortArrow).SortType := by
  refine ⟨?_⟩
  intro s
  rcases s with k | (s | t)
  · exact PEmpty.elim k
  · exact PEmpty.elim s.val
  · exact PEmpty.elim t.val

/-- There are no source-variable indices, so the raw map family needs no functions on a carrier. -/
theorem noSortMaps_unique
    (H : VariableMaps noSortArrow ClosedFixedTheoryEmptyExamples.emptyData noSortEndpoint noSortEndpoint) :
    H = noSortMaps := by
  funext s
  exact PEmpty.elim s.val

/-- The original one-sort empty-carrier model is an actual endpoint with empty fixed data. -/
def emptyCarrierEndpoint : oneSortTheory.fixedModels ClosedFixedTheoryEmptyExamples.emptyData :=
  ClosedFixedTheoryEmptyExamples.wrapModel NameOnlyFullExamples.emptyCarrierModel

/-- The map on the original empty carrier is constructed without an inhabitation premise. -/
def emptyCarrierMaps :
    VariableMaps oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData emptyCarrierEndpoint emptyCarrierEndpoint :=
  fun _ x => Empty.elim x

/-- The actual mixed structure exists for two independently supplied empty-carrier endpoints. -/
def emptyCarrierMixed : Structure (signature oneSortTheory oneSortTheory oneSortArrow) :=
  assembleStructure oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData
    emptyCarrierEndpoint emptyCarrierEndpoint emptyCarrierMaps

/-- Its left endpoint sort reads the original empty carrier in the actual mixed structure. -/
theorem emptyCarrierMixed_left_carrier :
    emptyCarrierMixed.carrier (leftSort oneSortTheory oneSortTheory ()) = Empty :=
  left_carrier ClosedFixedTheoryEmptyExamples.emptyData emptyCarrierEndpoint emptyCarrierEndpoint ()

/-- Its separate right endpoint sort also reads the independently supplied empty carrier. -/
theorem emptyCarrierMixed_right_carrier :
    emptyCarrierMixed.carrier (rightSort oneSortTheory oneSortTheory ()) = Empty :=
  right_carrier ClosedFixedTheoryEmptyExamples.emptyData emptyCarrierEndpoint emptyCarrierEndpoint ()

end SHIGURE.SemanticChanges.LiteralMixedEmptyExamples
