import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedMapSquare
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedDistinctMapExamples

/-! # Nontrivial actual comparisons of two constant Bool maps

Construction 7.5 compares independent endpoint models and their original H.
The source identity and target Bool negation compare constant false with
constant true. Both actual mixed models and all their original primitive
data are retained, before the endpoint comparison is read back.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps

open CategoryTheory LiteralMixed LiteralMixedEmptyExamples SharedPrimitiveNames

/-- The original prescribed structure on the empty fixed signature. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.emptyData

/-- The independently given original Bool family, before any comparison is chosen. -/
def raw (c : Bool) : VariableMaps oneSortArrow D boolEndpoint boolEndpoint := fun _ _ => c

/-- The actual canonical fixed comparison model for the original constant map. -/
def model (c : Bool) : ComparisonFixedModel oneSortArrow D := LiteralMixedDistinctMapExamples.fixedModel (raw c)

/-- Model API: the complete independent raw assembly remains the underlying structure. -/
theorem model_obj (c : Bool) :
    (model c).model.obj = assembleStructure oneSortArrow D boolEndpoint boolEndpoint (raw c) := rfl

/-- The original source carriers stay fixed by this comparison, while independent target Bool carriers are negated. -/
def carrierFlip : (s : SortName oneSortTheory oneSortTheory) →
    carrier D boolEndpoint boolEndpoint s → carrier D boolEndpoint boolEndpoint s
  | .inl k => PEmpty.elim k
  | .inr (.inl _) => id
  | .inr (.inr _) => Bool.not

/-- Comparison-value helper: a literal source-only name makes the source component the original identity. -/
private theorem flip_left_of_eq {s : SortName oneSortTheory oneSortTheory}
    (b : VariableSort oneSortTheory) (same : s = .inr (.inl b))
    (x : carrier D boolEndpoint boolEndpoint s) : carrierFlip s x = x := by
  cases same
  rfl

/-- Comparison-value helper: a literal target-only name gives original Bool negation under every carrier equality. -/
private theorem flip_right_of_eq {s : SortName oneSortTheory oneSortTheory}
    (b : VariableSort oneSortTheory) (same : s = .inr (.inr b))
    (e : carrier D boolEndpoint boolEndpoint s = Bool)
    (x : carrier D boolEndpoint boolEndpoint s) :
    cast e (carrierFlip s x) = !(cast e x) := by
  cases same
  rfl

/-- Every original source component remains the identity, at all original source values. -/
theorem carrierFlip_left (s : Unit)
    (x : carrier D boolEndpoint boolEndpoint (leftSort oneSortTheory oneSortTheory s)) :
    carrierFlip (leftSort oneSortTheory oneSortTheory s) x = x := by
  have nonfixed : s ∉ Set.range oneSortTheory.names.val.onSort := by
    rintro ⟨k, _⟩
    exact PEmpty.elim k
  exact flip_left_of_eq ⟨s, nonfixed⟩
    (left_nonfixed oneSortTheory.names.val.onSort oneSortTheory.names.val.onSort ⟨s, nonfixed⟩) x

/-- Every independent original target component is Bool negation after the original native-carrier readout. -/
theorem carrierFlip_right (s : Unit)
    (x : carrier D boolEndpoint boolEndpoint (rightSort oneSortTheory oneSortTheory s)) :
    cast (right_carrier D boolEndpoint boolEndpoint s)
        (carrierFlip (rightSort oneSortTheory oneSortTheory s) x) =
      !(cast (right_carrier D boolEndpoint boolEndpoint s) x) := by
  have nonfixed : s ∉ Set.range oneSortTheory.names.val.onSort := by
    rintro ⟨k, _⟩
    exact PEmpty.elim k
  exact flip_right_of_eq ⟨s, nonfixed⟩
    (right_nonfixed oneSortTheory.names.val.onSort oneSortTheory.names.val.onSort ⟨s, nonfixed⟩)
    (right_carrier D boolEndpoint boolEndpoint s) x

/-- Negating the original target carriers twice leaves every literal carrier component unchanged. -/
theorem carrierFlip_involutive (s : SortName oneSortTheory oneSortTheory)
    (x : carrier D boolEndpoint boolEndpoint s) : carrierFlip s (carrierFlip s x) = x := by
  rcases s with k | (b | c)
  · exact PEmpty.elim k
  · rfl
  · exact Bool.not_not x

/-- The source identity and target negation give an actual mixed structure map from constant c to its complement. -/
def structureFlip (c : Bool) : StructureMap (model c).model.obj (model (!c)).model.obj where
  onSort := carrierFlip
  total_comm n xs := by
    rcases n with n | s
    · rcases n with k | (b | d)
      · exact PEmpty.elim k
      · exact PEmpty.elim b.val
      · exact PEmpty.elim d.val
    · apply (Equiv.cast (right_carrier D boolEndpoint boolEndpoint
        (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) s.val))).injective
      simp only [Equiv.cast_apply]
      change cast (right_carrier D boolEndpoint boolEndpoint _)
          (carrierFlip (rightSort oneSortTheory oneSortTheory _)
            ((assembleStructure oneSortArrow D boolEndpoint boolEndpoint (raw c)).total (.inr s) xs)) =
        cast (right_carrier D boolEndpoint boolEndpoint _)
          ((assembleStructure oneSortArrow D boolEndpoint boolEndpoint (raw (!c))).total (.inr s)
            (xs.map carrierFlip))
      rw [carrierFlip_right, assembleStructure_map_readout, assembleStructure_map_readout]
      rfl
  relation_mem r := by
    rcases r with k | (b | c)
    · exact PEmpty.elim k
    · exact PEmpty.elim b.val
    · exact PEmpty.elim c.val
  partial_mem p := by
    rcases p with k | (b | c)
    · exact PEmpty.elim k
    · exact PEmpty.elim b.val
    · exact PEmpty.elim c.val
  partial_comm p := by
    rcases p with k | (b | c)
    · exact PEmpty.elim k
    · exact PEmpty.elim b.val
    · exact PEmpty.elim c.val
  quantity_comm q := by
    rcases q with k | (b | c)
    · exact PEmpty.elim k
    · exact PEmpty.elim b.val
    · exact PEmpty.elim c.val

/-- The actual fixed-model comparison map retains the original source identity and target negation. -/
def flipHom (c : Bool) : FixedModel.Hom (model c) (model (!c)) :=
  FixedModel.Hom.mk (ObjectProperty.homMk (structureFlip c)) (by intro k; exact PEmpty.elim k)

/-- Actual-comparison API: every literal carrier value is the explicitly specified original comparison component. -/
theorem flipHom_apply (c : Bool) (s : SortName oneSortTheory oneSortTheory)
    (x : (model c).model.obj.carrier s) :
    (flipHom c).modelHom.hom.onSort s x = carrierFlip s x := rfl

/-- An actual comparison isomorphism between the independent constant-false and constant-true mixed models. -/
def comparisonIso : model false ≅ model true where
  hom := flipHom false
  inv := flipHom true
  hom_inv_id := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    exact carrierFlip_involutive s x
  inv_hom_id := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    exact carrierFlip_involutive s x

/-- Reading the original actual H symbol gives its original constant value at every source-variable input. -/
theorem read_map_constant (c : Bool) (s : VariableSort oneSortTheory)
    (x : (readSource oneSortArrow D (model c)).model.obj.carrier s.val) :
    cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) s.val))
      (readVariableMaps oneSortArrow D (model c) s x) = c := by
  change cast (right_carrier D boolEndpoint boolEndpoint _)
    ((assembleStructure oneSortArrow D boolEndpoint boolEndpoint (raw c)).total (.inr s)
      (Assignment.cons x Assignment.empty)) = c
  rw [assembleStructure_map_readout]
  rfl

end SHIGURE.SemanticChanges.LiteralMixedBoolComparisonMaps
