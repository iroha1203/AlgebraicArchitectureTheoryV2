import Formal.SHIGURE.Part3.ConstrainedChanges.VariableNativeRuleRecords

/-!
# Comparisons of different translations with marked endpoints

A nullary relation is replaced by truth, its conjunction with itself, or
falsehood. Equivalent but different words have a comparison acting by Boolean
negation on both endpoints. A named point and a second chosen point move along
the same underlying primitive square.
-/

open CategoryTheory
open SHIGURE.SemanticChanges

namespace SHIGURE.ConstrainedChanges.VariableNativeExamples

open VariableNativeRecords

/-- Signature for the translation test of Definition 8.1. A nullary relation lets the replacement
formula vary independently of the maps on the single carrier. -/
private def signature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Unit
  Partial := Empty
  Quantity := Empty
  totalArity op := nomatch op
  relInputs _ := []
  partialArity op := nomatch op
  quantityArity op := nomatch op

/-- No required Law restricts the truth value of the nullary relation. -/
private def theory : Theory.{0} := ⟨signature, Empty, fun n => nomatch n⟩

/-- Structure for the comparison test of Definition 8.1. A true nullary relation leaves Boolean
negation available as a structure automorphism at both ends. -/
private def data : Structure signature where
  carrier _ := Bool
  total op := nomatch op
  relation _ := Set.univ
  partialDomain op := nomatch op
  partialValue op := nomatch op
  quantity op := nomatch op

/-- Use the supplied closed formula as the actual replacement of the relation. -/
private def replace (p : Formula signature []) : Interpretation theory theory where
  onSort := id
  translation :=
    { operation := fun op => match op with
        | .total f => nomatch f
        | .partialOp f => nomatch f
        | .quantity f => nomatch f
      relation := fun _ => p
      partialDomain := fun d => nomatch d }
  total f := nomatch f
  quantity f := nomatch f
  partialDefined f := nomatch f
  definedPartial f := nomatch f
  preserves n := nomatch n

/-- The raw state is the identity at both Boolean endpoints for each chosen formula. -/
private def output (p : Formula signature []) : Entry theory theory :=
  ⟨replace p, ⟨data, data, fun _ => id⟩⟩

/-- The truth replacement is mutually derivable with its repeated conjunction. -/
private theorem truth_equivalent :
    (replace .truth).Equivalent (replace (.conj .truth .truth)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro op
    cases op <;> rename_i n <;> exact nomatch n
  · intro r
    exact ⟨⟨.andIntro (.refl _) (.refl _)⟩, ⟨.andLeft _ _⟩⟩
  · intro d
    exact nomatch d

/-- The two equivalent interpretations retain syntactically different relation replacements. -/
theorem distinct_words : (replace .truth).translation.relation () ≠
    (replace (.conj .truth .truth)).translation.relation () := by
  intro h
  cases h

/-- Boolean negation preserves these primitive operations and the nullary relation. -/
private def negateMap : data ⟶ data where
  onSort := fun _ => Bool.not
  total_comm := fun f => nomatch f
  relation_mem := fun _ _ _ => Set.mem_univ _
  partial_mem := fun f => nomatch f
  partial_comm := fun f => nomatch f
  quantity_comm := fun f => nomatch f

/-- Boolean negation acts as a primitive automorphism of the two-element structure. -/
private def negate : data ≅ data where
  hom := negateMap
  inv := negateMap
  hom_inv_id := StructureMap.ext fun _ b => Bool.not_not b
  inv_hom_id := StructureMap.ext fun _ b => Bool.not_not b

/-- Both a named point and a chosen witness are transported by the actual source structure map. -/
private def points : Base theory theory ⥤ Type where
  obj x := (entry x).change.X.carrier () × (entry x).change.X.carrier ()
  map g := asHom fun p => (g.iso.hom.hom.2.left.onSort () p.1, g.iso.hom.hom.2.left.onSort () p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Transport the marked points contravariantly along inverses of the primitive isomorphisms. -/
private noncomputable def marks : Decorations theory theory :=
  ((Groupoid.invEquivalence (Base theory theory)).inverse ⋙ points ⋙ typeToCat).toPseudoFunctor'

/-- Fix the first Boolean point and retain the second point as a chosen witness. -/
private noncomputable def marked (p : Formula signature []) (b c : Bool) : Raw marks :=
  record marks (output p) (Discrete.mk (b, c))

/-- The primitive square negates both endpoints and identifies the two equivalent translations. -/
private def baseSwap : (⟨output .truth⟩ : Base theory theory) ⟶ ⟨output (.conj .truth .truth)⟩ :=
  compare truth_equivalent negate negate rfl

/-- The swap carries both the named point and the witness to their new values. -/
private noncomputable def swap : marked .truth false true ⟶ marked (.conj .truth .truth) true false := by
  refine ⟨⟨⟨baseSwap, Discrete.eqToHom ?_⟩, ⟨Groupoid.inv baseSwap, Discrete.eqToHom ?_⟩, ?_, ?_⟩⟩
  · rfl
  · rfl
  · apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
    exact @Subsingleton.elim (Discrete.mk (false, true) ⟶ Discrete.mk (false, true)) _ _ _
  · apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
    exact @Subsingleton.elim (Discrete.mk (true, false) ⟶ Discrete.mk (true, false)) _ _ _

/-- The successful first record is tested using its own relation replacement. -/
private theorem first_mem : Q marks (fun _ => True) (marked .truth false true) := by
  refine ⟨(fun n => nomatch n), (fun n => nomatch n), ⟨?_, ?_, ?_⟩, trivial⟩
  · intro op
    cases op <;> rename_i n <;> exact nomatch n
  · intro r a ha
    trivial
  · intro d
    exact nomatch d

/-- The actual change comparison acts by negation on both primitive endpoints, and the second
record passes the independent tests with its own different words. -/
theorem actual_swap :
    ∃ h : Q marks (fun _ => True) (marked (.conj .truth .truth) true false),
      ∃ g : (⟨marked .truth false true, first_mem⟩ : Adm marks (fun _ => True)) ⟶
          ⟨marked (.conj .truth .truth) true false, h⟩,
        g.hom = swap ∧
        (((sourceModel marks (fun _ => True)).map g).hom.onSort () false = true) ∧
        (((targetModel marks (fun _ => True)).map g).hom.onSort () true = false) ∧
        ((realChangeFunctor marks (fun _ => True)).map g).iso.hom.left =
          (NativeRuleRecords.fiberInclusion theory).map ((sourceModel marks (fun _ => True)).map g) ∧
        ((realChangeFunctor marks (fun _ => True)).map g).iso.hom.right =
          (NativeRuleRecords.fiberInclusion theory).map ((targetModel marks (fun _ => True)).map g) :=
  ⟨q_map marks _ (fun _ _ => trivial) swap first_mem, ObjectProperty.homMk swap, rfl, rfl, rfl, rfl, rfl⟩

/-- The same primitive square cannot carry a witness to the opposite of its transported value. -/
theorem witness_mismatch (g : marked .truth false true ⟶ marked (.conj .truth .truth) true true) :
    g.iso.hom.base ≠ baseSwap := by
  intro same
  have pointsEq := Discrete.eq_of_hom (witnessComparison marks g)
  change (false, true) = (points.map (Groupoid.inv g.iso.hom.base)) (true, true) at pointsEq
  rw [same] at pointsEq
  exact Bool.noConfusion (congrArg Prod.snd pointsEq)

/-- The false replacement has no comparison with the truth replacement on the same raw functions. -/
theorem false_has_no_comparison (g : marked .truth false true ⟶ marked .falsehood false true) : False := by
  have h := (Theory.ofInterpretation_eq_iff _ _).1 (class_eq marks g)
  obtain ⟨same, replacements⟩ := h
  have erase : same = rfl := Subsingleton.elim _ _
  cases erase
  exact ((replacements.2.1 ()).holds_iff data (fun n => nomatch n) Assignment.empty).1 trivial

end SHIGURE.ConstrainedChanges.VariableNativeExamples
