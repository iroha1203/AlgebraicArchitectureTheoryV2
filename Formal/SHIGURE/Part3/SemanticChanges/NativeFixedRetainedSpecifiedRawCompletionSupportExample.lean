import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionSupportObjects
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionEmptyExample

/-! # A concrete completed total object outside original support

Retain the single partial operation of the integral even-domain example in the
full context of its original primitive presentation. The completed diagram
gives an actual fixed total object at that index. Its original retained domain
still loses injectivity after scalar extension modulo two.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory TensorRealization

namespace EvenUnary

/-- The coefficient ring of the original even-domain example. -/
private abbrev scalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ

/-- The same lawless presentation whose original strict fiber is empty. -/
private abbrev theory (sig : Signature.{0}) : Specified.Presentation ℤ := RawShared.presentation sig

/-- Use the existing singleton theory index. -/
private abbrev Index := NativeFixedTotalGate.Index.{0}

/-- The original theory index at which the even domain is retained. -/
private def index : Index := ⟨PUnit.unit⟩

variable (sig : Signature.{0})

/-- The chosen representative at the sole index is the original theory identity. -/
private def chosen : ChosenContextInterpretations ℤ Index where
  presentation _ := theory sig
  rep _ := Specified.Interpretation.id (theory sig)
  unit _ := ⟨Classical.choice (Quotient.exact (show
    (Specified.Interpretation.id (theory sig)).program.arrow =
      (Specified.Interpretation.id (theory sig)).program.arrow from rfl)), rfl, rfl⟩
  composition _ _ := ⟨Classical.choice (Quotient.exact (show
    (Specified.Interpretation.id (theory sig)).program.arrow =
      (Specified.Interpretation.id (theory sig)).program.arrow ≫
        (Specified.Interpretation.id (theory sig)).program.arrow from (Category.comp_id _).symm)), rfl, rfl⟩
  identificationIndex := Empty
  identificationSource a := nomatch a
  identificationTarget a := nomatch a
  identificationLeft a := nomatch a
  identificationRight a := nomatch a
  identification a := nomatch a

/-- Keep the carrier and the original unary partial, including its specified input. -/
private def context : Specified.Context (theory sig) where
  total := {
    selected := (theory sig).totalTheory
    names := ⟨SignatureNames.identity _, Function.injective_id, Function.injective_id,
      Function.injective_id, Function.injective_id, Function.injective_id⟩
    lawName := id
    injectiveLaw := Function.injective_id
    law_eq l := nomatch l }
  relations := Set.univ
  partials := Set.univ
  relationInputs _ s _ := ⟨s, rfl⟩
  partialInputs _ s _ := ⟨s, rfl⟩
  partialOutput p := ⟨((theory sig).partialArity p.val).output, rfl⟩

/-- Every original total declaration belongs to the chosen full context. -/
private theorem keeps (d : Declaration (theory sig).totalTheory) : d ∈ (context sig).total.kept := by
  cases d with
  | sort s => exact ⟨s, rfl⟩
  | total f => exact ⟨f, rfl⟩
  | quantity q => exact ⟨q, rfl⟩
  | law l => exact ⟨l, rfl⟩

/-- The full context supports the chosen representative and both comparisons. -/
private def contexts : (chosen sig).ContextFamily :=
  ⟨fun _ => context sig, {
    representative := fun _ => ⟨{
      sorts := fun _ => keeps sig _
      total := fun _ _ _ => keeps sig _
      quantity := fun _ _ _ => keeps sig _
      laws := fun _ _ _ => keeps sig _ }, fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
    unit := fun _ => ⟨fun _ _ _ => keeps sig _, fun _ _ _ => keeps sig _⟩
    composition := fun _ _ => ⟨fun _ _ _ => keeps sig _, fun _ _ _ => keeps sig _⟩
    identificationLeft a := nomatch a
    identificationRight a := nomatch a
    identification a := nomatch a }⟩

/-- The fixed vocabulary is the whole original signature. -/
private def names (i : Index) : Subsignature sig ((chosen sig).presentation i).signature :=
  ⟨SignatureNames.identity sig, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩

/-- The comparison is the original right unit on the entire named program. -/
private def kept {i l : Index} (f : i ⟶ l) : TensorTheory.ComparisonWitness
    (((chosen sig).rep f).comp (RawShared.inclusion (names sig i))).program
    (RawShared.inclusion (names sig l)).program :=
  Classical.choice (Quotient.exact (show
    (RawShared.inclusion (names sig i)).program.arrow ≫ ((chosen sig).rep f).program.arrow =
      (RawShared.inclusion (names sig l)).program.arrow from Category.comp_id _))

/-- The full context supports the original fixed-vocabulary comparison. -/
private theorem trees {i l : Index} (f : i ⟶ l) : ComparisonSupported (kept sig f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names sig i) ((contexts sig).val i)).total
    ((contexts sig).val l).total :=
  ⟨fun _ _ _ => keeps sig _, fun _ _ _ => keeps sig _⟩

/-- The representative preserves the shared relation names. -/
private theorem keptRelations {i l : Index} (f : i ⟶ l) (r : sig.Rel) :
    ((chosen sig).rep f).relation ((names sig i).val.onRel r) = (names sig l).val.onRel r := rfl

/-- The representative preserves the actual unary partial. -/
private theorem keptPartials {i l : Index} (f : i ⟶ l) (p : sig.Partial) :
    ((chosen sig).rep f).partialOp ((names sig i).val.onPartial p) = (names sig l).val.onPartial p := rfl

/-- The original strict primitive fiber used by the even-domain witness. -/
private abbrev StrictFiber (raw : TensorDomainStructure.Diagrams scalars sig) :=
  (modelProperty (theory sig) scalars).ι.Fiber raw

/-- Fixing every primitive uses the identity pullback of the entire completed diagram. -/
private def completedFixed (raw : TensorDomainStructure.Diagrams scalars sig)
    (X : StrictFiber sig (complete scalars raw).obj) :
    FixedModels (P := theory sig) (names sig index) scalars (complete scalars raw).obj := by
  refine ⟨X.val, ?_⟩
  let inc : Specified.Interpretation (theory sig) (theory sig) := RawShared.inclusion (names sig index)
  let identity : Specified.Interpretation (theory sig) (theory sig) := Specified.Interpretation.id (theory sig)
  have sameArrow : inc.arrow = identity.arrow := by
    apply Quotient.sound
    refine ⟨RetainedPointwise.equivalent_of_programs inc.program identity.program ?_, rfl, rfl⟩
    exact subst_ext_pointwise rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  have sameReduct := RawShared.inclusion_forget (P := theory sig) (names sig index) scalars
  change (fixedReduct (P := theory sig) (names sig index) scalars).obj X.val = _
  calc
    _ = ((pullback inc scalars ⋙ RawShared.forget sig scalars).obj X.val) :=
      (Functor.congr_obj sameReduct X.val).symm
    _ = (complete scalars raw).obj := by
      rw [pullback_of_arrow_eq inc identity sameArrow scalars,
        show pullback identity scalars = 𝟭 _ from theory_identity (theory sig) scalars]
      exact X.property

/-- Retain the native completed model at the original theory index. -/
private def completedTotal (raw : TensorDomainStructure.Diagrams scalars sig)
    (X : StrictFiber sig (complete scalars raw).obj) :
    FixedRetained.Total (chosen sig) (contexts sig) (names sig) (@kept sig) (@trees sig)
      (@keptRelations sig) (@keptPartials sig) scalars (complete scalars raw).obj :=
  ⟨index, (RetainedPointwise.Specified.retainedFixedModels (K := theory sig) (P := theory sig)
    (names sig index) (context sig) scalars (complete scalars raw).obj).obj (completedFixed sig raw X)⟩

/-- Reindexing an input tensor reflects injectivity of a domain inclusion after every scalar extension. -/
private theorem original_slot_admitted {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (D : Submodule R N) (admitted : UniversallyInjective (D.comap e.toLinearMap).subtype) :
    UniversallyInjective D.subtype := by
  intro S _ _ x y same
  let q := (e.ofSubmodule' D).baseChange R S _ _
  have square : D.subtype.comp (e.ofSubmodule' D).toLinearMap =
      e.toLinearMap.comp (D.comap e.toLinearMap).subtype :=
    LinearMap.ext fun _ => rfl
  have extended := congrArg (fun f : D.comap e.toLinearMap →ₗ[R] N => f.baseChange S) square
  simp only [LinearMap.baseChange_comp] at extended
  have commute z : D.subtype.baseChange S (q z) =
      e.toLinearMap.baseChange S ((D.comap e.toLinearMap).subtype.baseChange S z) :=
    DFunLike.congr_fun extended z
  apply q.symm.injective
  apply admitted S
  apply (e.baseChange R S _ _).injective
  change e.toLinearMap.baseChange S ((D.comap e.toLinearMap).subtype.baseChange S (q.symm x)) =
      e.toLinearMap.baseChange S ((D.comap e.toLinearMap).subtype.baseChange S (q.symm y))
  rw [← commute, ← commute, q.apply_symm_apply, q.apply_symm_apply]
  exact same

/-- The full context keeps each original domain inclusion up to input reindexing. -/
private theorem original_admitted (raw : TensorDomainStructure.Diagrams scalars sig)
    (admitted : (RetainedPointwise.Specified.retainedData (K := theory sig)
      (names sig index) (context sig) scalars raw).AdmitsBaseChange) :
    raw.AdmitsBaseChange := by
  intro p
  let C := RetainedPointwise.Specified.retainedContext (K := theory sig) (names sig index) (context sig)
  let p' : C.selected.Partial := ⟨p, Set.mem_univ _⟩
  let shared : Subsignature C.selected.signature (theory sig).signature :=
    RetainedPointwise.Specified.sharedNames (K := theory sig) (names sig index) (context sig)
  let sub := fixedNamesSubstitution (P := theory sig) shared scalars
  let e := domainInputs (S := C.selected.signature) raw.toTensorStructure sub.onSort _ _
    (sub.partialInputs p')
  exact original_slot_admitted e (raw.dom p) (admitted p')

end EvenUnary

/-- The concrete even-domain completion produces an actual fixed total object at
its original theory index whose original retained datum is outside support. -/
theorem even_domain_completed_total_not_originally_admitted :
    ∃ (sig : Signature.{0}) (raw : TensorDomainStructure.Diagrams EvenUnary.scalars sig)
      (X : FixedRetained.Total (EvenUnary.chosen sig) (EvenUnary.contexts sig) (EvenUnary.names sig)
        (@EvenUnary.kept sig) (@EvenUnary.trees sig) (@EvenUnary.keptRelations sig)
        (@EvenUnary.keptPartials sig) EvenUnary.scalars (complete EvenUnary.scalars raw).obj),
      X.base = EvenUnary.index ∧
        ¬ originallyAdmitted (EvenUnary.chosen sig) (EvenUnary.contexts sig) (EvenUnary.names sig)
          (@EvenUnary.kept sig) (@EvenUnary.trees sig) (@EvenUnary.keptRelations sig)
          (@EvenUnary.keptPartials sig) EvenUnary.scalars raw (complete EvenUnary.scalars raw).obj X := by
  obtain ⟨sig, raw, empty, ⟨completed⟩⟩ := even_domain_completion_can_inhabit
  refine ⟨sig, raw, EvenUnary.completedTotal sig raw completed, rfl, ?_⟩
  intro admitted
  exact empty.false ⟨⟨raw, EvenUnary.original_admitted sig raw admitted, fun l => nomatch l⟩, rfl⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
