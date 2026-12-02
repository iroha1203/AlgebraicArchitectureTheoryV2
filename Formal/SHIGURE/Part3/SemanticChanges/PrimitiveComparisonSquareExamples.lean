import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonSquares
import Formal.SHIGURE.Part3.SemanticChanges.NativeCartesianInputs
import Mathlib.Tactic.FinCases

/-!
# Actual pullback action tests for raw comparison squares

A single admitted object has one carrier sort and no primitive declarations.
Its arrows are all functions on that carrier. The constant Bool functor and
a genuine conjugation automorphism on the three-state carrier both preserve
object carriers, while their actual map components distinguish raw squares
from semantic comma squares. Identity pullback supplies the positive control.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.PrimitiveComparisonSquareExamples

open PrimitiveComparisonSquares

/-- One carrier name and no primitive names isolate the actual morphism action. -/
private def signature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- There are no additional Laws in the carrier-action fixtures. -/
private def theory : Theory := ⟨signature, Empty, Empty.elim⟩

/-- The Cartesian input apparatus is inherited from the actual native rule;
all admitted objects have the specified single carrier and no primitives. -/
private def rule (X : Type) : StructureRule signature (Cat.of Type) Unit where
  carrier _ _ := X
  Ambient := (NativeCartesian.rule theory).Ambient
  view := (NativeCartesian.rule theory).view
  view_faithful := (NativeCartesian.rule theory).view_faithful
  input := (NativeCartesian.rule theory).input
  positionalInput := (NativeCartesian.rule theory).positionalInput
  inputIso := (NativeCartesian.rule theory).inputIso
  unaryIso := (NativeCartesian.rule theory).unaryIso
  monoidal := (NativeCartesian.rule theory).monoidal
  fullInput := (NativeCartesian.rule theory).fullInput
  fullInput_nil := (NativeCartesian.rule theory).fullInput_nil
  fullInput_cons := (NativeCartesian.rule theory).fullInput_cons
  multipleInputComparison := (NativeCartesian.rule theory).multipleInputComparison
  multipleInputComparison_epi := (NativeCartesian.rule theory).multipleInputComparison_epi
  pointObject := (NativeCartesian.rule theory).pointObject
  pointUnit := (NativeCartesian.rule theory).pointUnit
  nullaryInput := (NativeCartesian.rule theory).nullaryInput
  total _ f := nomatch f
  relation _ r := nomatch r
  domain _ p := nomatch p
  partialValue _ p := nomatch p
  quantity _ q := nomatch q

/-- The unique admitted endpoint carries all endomorphisms of the state set. -/
private abbrev endpoint (X : Type) : (rule X).Category := ()

/-- With no primitives every carrier function is an actual preserving arrow. -/
private def arrow {X : Type} (f : X → X) : endpoint X ⟶ endpoint X :=
  ⟨fun _ => ↾f,
    { total := fun f => nomatch f
      relation := fun r => nomatch r
      partialOp := fun p => nomatch p
      quantity := fun q => nomatch q }⟩

/-- An actual state equivalence determines the actual endpoint isomorphism. -/
private def endpointIso {X : Type} (e : X ≃ X) : endpoint X ≅ endpoint X where
  hom := arrow e
  inv := arrow e.symm
  hom_inv_id := by
    apply Subtype.ext
    funext s
    apply ConcreteCategory.hom_ext (C := Type)
    intro x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply Subtype.ext
    funext s
    apply ConcreteCategory.hom_ext (C := Type)
    intro x
    exact e.apply_symm_apply x

/-- The independent all-sort comparison family consists of identity functions. -/
private def identityFamily (X : Type) : RawCarrierFamily (rule X) (rule X) id (endpoint X) (endpoint X) :=
  fun _ => 𝟙 X

/-- Every pullback on this single-object category has the same object carriers. -/
private theorem carrierIdentification {X : Type} (P : (rule X).Category ⥤ (rule X).Category) :
    PullbackCarrierIdentification (rule X) (rule X) P id := fun _ _ => rfl

/-- Identity pullback has the actual carrier action required by Setting 7.1. -/
theorem identity_pull_map (X : Type) :
    PullbackCarrierMapLaw (rule X) (rule X) (𝟭 _) id (carrierIdentification (𝟭 _)) := by
  intro B B' b s
  change b.val s ≫ 𝟙 X = 𝟙 X ≫ b.val s
  apply ConcreteCategory.hom_ext (C := Type)
  intro x
  rfl

/-- Boolean negation is its own inverse on the actual carrier. -/
private def booleanNegation : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The constant Bool pullback sends every actual endomorphism to identity. -/
private def constantBool : (rule Bool).Category ⥤ (rule Bool).Category :=
  (Functor.const (rule Bool).Category).obj (endpoint Bool)

/-- Object carrier agreement does not give the map law: Boolean negation
is sent to identity by the actual constant functor. -/
theorem constantBool_rejects_pull_map :
    ¬ PullbackCarrierMapLaw (rule Bool) (rule Bool) constantBool id
      (carrierIdentification constantBool) := by
  intro law
  have bad := congrArg (fun f : Bool ⟶ Bool => f false) (law (arrow Bool.not) ())
  change false = true at bad
  cases bad

/-- Boolean negation at the right endpoint satisfies the semantic square
for constant pullback and fails the independently written raw square. -/
theorem constantBool_semantic_only :
    (Iso.refl (endpoint Bool)).hom ≫ (𝟙 (endpoint Bool)) =
      (𝟙 (endpoint Bool)) ≫ constantBool.map (endpointIso booleanNegation).hom ∧
    ¬ RawSquare (identityFamily Bool) (identityFamily Bool)
      (Iso.refl (endpoint Bool)) (endpointIso booleanNegation) := by
  refine ⟨rfl, ?_⟩
  intro square
  have bad := congrArg (fun f : Bool ⟶ Bool => f false) (square ())
  change false = true at bad
  cases bad

/-- Conjugation uses the actual state equivalence before and after each map.
This is an actual functor on all endomorphisms, including noninvertible ones. -/
private def conjugatePull {X : Type} (e : X ≃ X) : (rule X).Category ⥤ (rule X).Category where
  obj A := A
  map f := ⟨fun s => ↾fun x => e (f.val s (e.symm x)),
    { total := fun f => nomatch f
      relation := fun r => nomatch r
      partialOp := fun p => nomatch p
      quantity := fun q => nomatch q }⟩
  map_id A := by
    apply Subtype.ext
    funext s
    apply ConcreteCategory.hom_ext (C := Type)
    intro x
    exact e.apply_symm_apply x
  map_comp f g := by
    apply Subtype.ext
    funext s
    apply ConcreteCategory.hom_ext (C := Type)
    intro x
    change e (g.val s (f.val s (e.symm x))) =
      e (g.val s (e.symm (e (f.val s (e.symm x)))))
    rw [e.symm_apply_apply]

/-- Conjugation by the inverse equivalence recovers every actual carrier map. -/
private theorem conjugatePull_inverse {X : Type} (e : X ≃ X)
    {A B : (rule X).Category} (f : A ⟶ B) :
    (conjugatePull e.symm).map ((conjugatePull e).map f) = f := by
  apply Subtype.ext
  funext s
  apply ConcreteCategory.hom_ext (C := Type)
  intro x
  change e.symm (e (f.val s (e.symm (e x)))) = f.val s x
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- The three-state example uses a genuine automorphism of the semantic
category; it is fully faithful and surjective on objects. -/
theorem conjugatePull_isEquivalence {X : Type} (e : X ≃ X) :
    (conjugatePull e).IsEquivalence := by
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ?_ }
  · intro A B f g same
    have recovered := congrArg (fun k => (conjugatePull e.symm).map k) same
    change (conjugatePull e.symm).map ((conjugatePull e).map f) =
      (conjugatePull e.symm).map ((conjugatePull e).map g) at recovered
    exact (conjugatePull_inverse e f).symm.trans
      (recovered.trans (conjugatePull_inverse e g))
  · intro A B f
    exact ⟨(conjugatePull e.symm).map f, conjugatePull_inverse e.symm f⟩
  · exact (conjugatePull e).essSurj_of_surj fun A => ⟨A, rfl⟩

/-- The coordinate change exchanges states zero and one. -/
private abbrev transposition01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The right endpoint comparison exchanges states one and two. -/
private abbrev transposition12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Its conjugate exchanges states zero and two. -/
private abbrev transposition02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- The genuine three-state conjugation preserves carriers and fails the
specified map law on the actual transposition of states one and two. -/
theorem conjugation_rejects_pull_map :
    ¬ PullbackCarrierMapLaw (rule (Fin 3)) (rule (Fin 3))
      (conjugatePull transposition01) id (carrierIdentification _) := by
  intro law
  have bad := congrArg (fun f : Fin 3 ⟶ Fin 3 => f 0)
    (law (endpointIso transposition12).hom ())
  change (2 : Fin 3) = 0 at bad
  exact (by decide : (2 : Fin 3) ≠ 0) bad

/-- Equal transpositions at both endpoints commute with the raw identity
symbols and fail the square for the actual conjugating pullback functor. -/
theorem conjugation_raw_only :
    RawSquare (identityFamily (Fin 3)) (identityFamily (Fin 3))
      (endpointIso transposition12) (endpointIso transposition12) ∧
    ¬ ((endpointIso transposition12).hom ≫ (𝟙 (endpoint (Fin 3))) =
      (𝟙 (endpoint (Fin 3))) ≫
        (conjugatePull transposition01).map (endpointIso transposition12).hom) := by
  refine ⟨?_, ?_⟩
  · intro s
    change (arrow transposition12).val s ≫ 𝟙 (Fin 3) =
      𝟙 (Fin 3) ≫ (arrow transposition12).val s
    apply ConcreteCategory.hom_ext (C := Type)
    intro x
    rfl
  · intro square
    have bad := congrArg (fun f : endpoint (Fin 3) ⟶ endpoint (Fin 3) => f.val () (0 : Fin 3)) square
    change (0 : Fin 3) = 2 at bad
    exact (by decide : (0 : Fin 3) ≠ 2) bad

/-- The conjugated left transposition gives an actual semantic square with
invertible endpoints and fails the independent raw identity-symbol square. -/
theorem conjugation_semantic_only :
    ((endpointIso transposition02).hom ≫ (𝟙 (endpoint (Fin 3)))) =
      (𝟙 (endpoint (Fin 3))) ≫
        (conjugatePull transposition01).map (endpointIso transposition12).hom ∧
    ¬ RawSquare (identityFamily (Fin 3)) (identityFamily (Fin 3))
      (endpointIso transposition02) (endpointIso transposition12) := by
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    funext s
    apply ConcreteCategory.hom_ext (C := Type)
    intro x
    change Fin 3 at x
    change transposition02 x = transposition01 (transposition12 (transposition01.symm x))
    fin_cases x <;> decide
  · intro square
    have bad := congrArg (fun f : Fin 3 ⟶ Fin 3 => f 0) (square ())
    change (2 : Fin 3) = 0 at bad
    exact (by decide : (2 : Fin 3) ≠ 0) bad

end SHIGURE.SemanticChanges.PrimitiveComparisonSquareExamples
