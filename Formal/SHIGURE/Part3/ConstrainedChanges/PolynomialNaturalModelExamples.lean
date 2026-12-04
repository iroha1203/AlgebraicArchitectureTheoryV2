import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalMapExamples
import Formal.SHIGURE.Part1.Models

/-!
# A nonlinear polynomial family as actual SHIGURE models

The raw square family of Chapter 8.2 is interpreted as a total operation
in the Part 1 signature, structure, and model API. Every integer-algebra
homomorphism induces an actual arrow of the model category. In particular,
reduction from integers to `ZMod 2` preserves this nonlinear operation.

## Implementation notes

There is one sort and one unary total symbol. The theory has no additional
Laws: this example tests total-operation semantics and preservation, rather
than imposing additivity on a nonlinear operation. It uses `Structure`
directly because a tensor structure would impose multilinearity. The
coefficient algebra's ring structure supplies the square and its naturality.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples

open CategoryTheory MvPolynomial

/-- The Chapter 8 square example uses a single unary total operation of Part 1. -/
def signature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[()], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- There are no partial symbols, so the ordinary Part 1 total-term API applies. -/
instance : IsEmpty signature.Partial := ⟨fun p => nomatch p⟩

/-- The unary signature with no additional required Laws. -/
def theory : Theory.{0} := ⟨signature, Empty, fun l => nomatch l⟩

/-- The raw natural square, interpreted on the actual carrier of each integer algebra. -/
def realization (S : Type) [CommRing S] : Structure signature where
  carrier _ := S
  total _ xs := (Examples.square ℤ).app S (fun _ => xs .here) ()
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- The full model subcategory contains this actual Part 1 square structure. -/
def model (S : Type) [CommRing S] : Model theory :=
  ⟨realization S, fun l => nomatch l⟩

/-- On the unary input assignment, the total operation is the ordinary square. -/
theorem realization_total (S : Type) [CommRing S] (x : S) :
    (realization S).total () (Assignment.cons x Assignment.empty) = x ^ 2 := rfl

/-- The actual model operation agrees with the polynomial extracted at the generic input. -/
theorem realization_total_eq_aeval (S : Type) [CommRing S] (x : S) :
    (model S).obj.total () (Assignment.cons x Assignment.empty) =
      aeval (fun _ : Unit => x) ((X () : MvPolynomial Unit ℤ) ^ 2) := by
  exact (evaluate_extract_apply (Examples.square ℤ) S (fun _ => x) ()).symm

/-- The square term uses the ordinary total-symbol syntax of Part 1. -/
def squareTerm : Term signature [()] () :=
  let input : Term signature [()] () := .var .here
  Term.app (sig := signature) (.total ()) (Term.argsCons input Term.argsNil)

/-- The square term evaluates on every input of the actual structure. -/
theorem squareTerm_evaluates (S : Type) [CommRing S]
    (e : Assignment (realization S).carrier [()]) :
    squareTerm.Evaluates (realization S) e ((fun x : S => (x ^ 2 : S)) (e .here)) := by
  unfold squareTerm
  let xs : Assignment (realization S).carrier [()] :=
    Assignment.cons (e .here) Assignment.empty
  refine (Term.evaluates_app_at (sig := signature) (.total ()) _
    (realization S) e xs ?_ _).2 ?_
  · intro s i
    cases i with
    | here => rfl
    | there i => nomatch i
  · exact (Structure.graph_total_iff (realization S) () xs _).2 rfl

/-- An actual algebra homomorphism preserves the raw square as a Part 1 structure map. -/
def structureMap {S T : Type} [CommRing S] [CommRing T] (f : S →ₐ[ℤ] T) :
    StructureMap (realization S) (realization T) where
  onSort _ := f
  total_comm _ xs := (Examples.square ℤ).naturality f (fun _ => xs .here) ()
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q := nomatch q

/-- The algebra homomorphism gives an actual arrow in the existing SHIGURE model category. -/
def modelMap {S T : Type} [CommRing S] [CommRing T] (f : S →ₐ[ℤ] T) :
    model S ⟶ model T :=
  ObjectProperty.homMk (structureMap f)

/-- Carrier evaluation of the model arrow is the original algebra homomorphism. -/
theorem modelMap_apply {S T : Type} [CommRing S] [CommRing T]
    (f : S →ₐ[ℤ] T) (x : S) :
    (modelMap f).hom.onSort () x = f x := rfl

/-- Identity algebra maps induce identity arrows of the actual model category. -/
theorem modelMap_id (S : Type) [CommRing S] :
    modelMap (AlgHom.id ℤ S) = 𝟙 (model S) := by
  apply Model.hom_ext
  intro s x
  rfl

/-- Composition of algebra maps agrees with composition of the induced model arrows. -/
theorem modelMap_comp {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    (f : S →ₐ[ℤ] T) (g : T →ₐ[ℤ] U) :
    modelMap (g.comp f) = modelMap f ≫ modelMap g := by
  apply Model.hom_ext
  intro s x
  rfl

/-- Concrete change of coefficient algebra: reduction of integers modulo two. -/
def reductionModTwo : model ℤ ⟶ model (ZMod 2) :=
  modelMap (Algebra.ofId ℤ (ZMod 2))

/-- Reduction preserves the nonlinear square as an actual model operation. -/
theorem reductionModTwo_total (x : ℤ) :
    reductionModTwo.hom.onSort ()
        ((model ℤ).obj.total () (Assignment.cons x Assignment.empty)) =
      (model (ZMod 2)).obj.total ()
        (Assignment.cons (reductionModTwo.hom.onSort () x) Assignment.empty) := by
  simpa only [Assignment.map_cons, Assignment.map_empty] using
    reductionModTwo.hom.total_comm () (Assignment.cons x Assignment.empty)

/-- The concrete model arrow sends the integer `3` to the nonzero residue `1`. -/
theorem reductionModTwo_three : reductionModTwo.hom.onSort () (3 : ℤ) = (1 : ZMod 2) := by
  change (algebraMap ℤ (ZMod 2)) (3 : ℤ) = (1 : ZMod 2)
  decide

/-- This actual model arrow is noninjective: the distinct integers `0` and `2` coincide. -/
theorem reductionModTwo_not_injective :
    ¬ Function.Injective (reductionModTwo.hom.onSort ()) := by
  intro h
  have same : reductionModTwo.hom.onSort () (0 : ℤ) =
      reductionModTwo.hom.onSort () (2 : ℤ) := by
    change (algebraMap ℤ (ZMod 2)) (0 : ℤ) = (algebraMap ℤ (ZMod 2)) (2 : ℤ)
    decide
  have bad := h same
  norm_num at bad

end SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.ModelExamples
