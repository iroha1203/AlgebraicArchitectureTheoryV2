import Formal.SHIGURE.Part3.SemanticChanges.TypedTensorOperandForests
import Formal.SHIGURE.Part3.SemanticChanges.SupportedInputExamples

/-!
# Applying independent unary operations to two original input factors

The two sorts of the fixed vocabulary each carry a unary primitive. The rule
and model are arbitrary, so the two actual arrows need only have their declared
types. In a module rule they may be arbitrary linear operations.
-/

open CategoryTheory
open scoped MonoidalCategory

universe v w t h d hp dp

namespace SHIGURE.SemanticChanges.TypedTensorOperandExamples

open CanonicalPrimitive.Intrinsic
open SupportedInputExamples (signature)

private abbrev pair : List signature.SortType := [false, true]

/-- Apply the primitive named by the chosen sort to this occurrence. -/
private def atPosition {s : Bool} (i : Var pair s) : Term signature pair s :=
  Term.app (Operation.total s : Operation signature)
    (Assignment.cons (Term.var i : Term signature pair s) .empty).get

/-- The two original trees read the left and right occurrence, respectively. -/
def operands : Assignment (Term signature pair) pair :=
  .cons (atPosition .here) (.cons (atPosition (.there .here)) .empty)

private def occurrences : Assignment (Var pair) pair :=
  (Assignment.cons (.here : Var pair false) .empty).append
    ((Assignment.cons (.there .here : Var pair true) .empty).append .empty)

private theorem occurrences_eq : occurrences = ⟨fun i => i⟩ := by
  apply Assignment.ext
  intro s i
  cases i with
  | here => rfl
  | there i =>
    cases i with
    | here => rfl
    | there i => exact nomatch i

variable {C : Cat.{v,w}} {O : Type t} {r : StructureRule.{0,v,w,t,h,d} signature C O} {B : O}
variable (F : CanonicalPrimitive.Intrinsic.Structure.{0,v,w,t,h,d,hp,dp} r B)

private def unaryValue (s : Bool) : Word r B [s] ⟶ SortObject r B s :=
  orderedInputPresentation r [s] (r.carrier B) ≫ r.total B s

/-- Each primitive consumes its own word before the two results are tensored.
The final arrow passes that tensor to the actual binary input of the rule. -/
theorem operandWord_two_primitives :
    letI := r.monoidal
    operandWord F operands = some
      ((splitWord r B [false] [true]).hom ≫
        (unaryValue false ⊗ₘ ((splitWord r B [true] []).hom ≫
          (unaryValue true ⊗ₘ 𝟙 (Word r B [])))) ≫
        orderedInputPresentation r pair (r.carrier B)) := by
  letI := r.monoidal
  have hr : routeWord F (fun i => occurrences i) = some (𝟙 (Word r B pair)) := by
    rw [occurrences_eq]
    exact routeWord_identity F pair
  change (do
    let route ← routeWord F (fun i => occurrences i)
    return route ≫
      ((splitWord r B [false] [true]).hom ≫
        ((𝟙 _ ≫ unaryValue false) ⊗ₘ ((splitWord r B [true] []).hom ≫
          ((𝟙 _ ≫ unaryValue true) ⊗ₘ 𝟙 (Word r B []))))) ≫
        orderedInputPresentation r pair (r.carrier B)) = _
  rw [hr]
  simp [Category.assoc]

private abbrev tensorRule (k : Type) [CommRing k] :=
  tensorStructureRule k signature
    ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

variable {k : Type} [CommRing k] {A : TensorStructure k signature}

private instance : IsIso (orderedInputPresentation (tensorRule k) pair ((tensorRule k).carrier A)) := by
  change IsIso ((orderedFullInput (tensorRule k) ((tensorRule k).carrier A) pair).inv ≫ 𝟙 _)
  infer_instance

/-- Independent unary applications form an actual tensor operand forest on arbitrary
module carriers, with arbitrary primitive linear maps at the two declared sorts. -/
noncomputable def moduleForest (F : CanonicalPrimitive.Intrinsic.Structure (tensorRule k) A) :
    OperandForest F pair pair where
  terms := @operands.get
  descends := by
    obtain ⟨w, hw⟩ : ∃ w, operandWord F operands = some w := ⟨_, operandWord_two_primitives F⟩
    refine ⟨inv (orderedInputPresentation (tensorRule k) pair ((tensorRule k).carrier A)) ≫ w, ?_⟩
    rw [IsIso.hom_inv_id_assoc]
    exact hw

/-- The two maps under the tensor sign are the usual typed tensor-expression
evaluations of the two original primitive names in the module model. -/
theorem moduleForest_on_word (F : CanonicalPrimitive.Intrinsic.Structure (tensorRule k) A) :
    let r := tensorRule k
    letI := r.monoidal
    let read (s : Bool) : Word r A [s] ⟶ SortObject r A s :=
      orderedInputPresentation r [s] (r.carrier A) ≫
        ModuleCat.ofHom ((TensorExpression.total (sig := signature) s).eval A)
    orderedInputPresentation r pair (r.carrier A) ≫ (moduleForest F).map =
      (splitWord r A [false] [true]).hom ≫
        (read false ⊗ₘ ((splitWord r A [true] []).hom ≫
          (read true ⊗ₘ 𝟙 (Word r A [])))) ≫ orderedInputPresentation r pair (r.carrier A) :=
  Option.some.inj ((moduleForest F).map_spec.symm.trans (operandWord_two_primitives F))

section Substitution

universe u
variable {T : Signature.{u}} {V : Cat.{v,w}} {M : Type t}
    {q : StructureRule.{u,v,w,t,h,d} T V M} {A : M}
    {Γ : List T.SortType} {s : T.SortType}

/-- Substitute an arbitrary term at a new position, preserving all the original variables. -/
private def replaceUnused (c : Term T Γ s) : Substitution T (s :: Γ) Γ :=
  ⟨(Assignment.cons c (⟨fun i => .var i⟩ : Assignment (Term T Γ) Γ)).get⟩

/-- Substituting even a nonidentity scalar or a partial operation into an unused
position of the variable family leaves the entire actual input presentation intact. -/
theorem operandWord_unused (F : CanonicalPrimitive.Intrinsic.Structure.{u,v,w,t,h,d,hp,dp} q A)
    (c : Term T Γ s) :
    operandWord F (⟨fun i => (Term.var (.there i)).substitute (replaceUnused c)⟩ :
      Assignment (Term T Γ) Γ) = some (orderedInputPresentation q Γ (q.carrier A)) :=
  operandWord_identity F Γ

end Substitution

end SHIGURE.SemanticChanges.TypedTensorOperandExamples
