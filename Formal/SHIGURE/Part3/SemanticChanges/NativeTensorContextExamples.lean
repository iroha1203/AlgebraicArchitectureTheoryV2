import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorMixedTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorGateExamples
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextExamples

/-! # Actual context and whole-domain consumers for tensor semantics

The initial G3 test uses the already independent rational models with whole
source relation/domain and zero target relation/domain. A zero carrier map
gives an actual native arrow, while the original identity carrier map is
excluded by the whole domain. Subsequent context transport consumes the
original chosen-context families, not an additional closure certificate.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeContextExamples

open CategoryTheory TensorRealization
open NativeGateExamples.Domains
open scoped TensorProduct

/-- The actual zero map on the original independent source and target
carriers, before relation/domain preservation is proved. -/
def zeroCarrier : (model true).obj.toTensorStructure ⟶ (model false).obj.toTensorStructure where
  onSort _ := 0
  preservesTotal f := nomatch f
  preservesQuantity q := nomatch q

/-- Every vector of the whole unary input tensor maps to zero. This uses
tensor generation, rather than testing only a distinguished pure vector. -/
theorem zeroCarrier_input (x : Input) : TensorDomainStructure.inputMap zeroCarrier [()] x = 0 := by
  have zeroMap : TensorDomainStructure.inputMap zeroCarrier [()] = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro xs
    change PiTensorProduct.map (fun _ => (0 : ℚ →ₗ[ℚ] ℚ)) (PiTensorProduct.tprod ℚ xs) = 0
    rw [PiTensorProduct.map_tprod]
    exact (PiTensorProduct.tprod ℚ).map_coord_zero ⟨(), .here⟩ rfl
  rw [zeroMap, LinearMap.zero_apply]

/-- The independently supplied zero family preserves the entire original
relation submodule, partial domain, and partial value. -/
def zeroLinearArrow : TensorDomainStructure.LinearArrow (model true).obj (model false).obj where
  underlying := zeroCarrier
  relation r x := by
    change TensorDomainStructure.inputMap zeroCarrier [()] x.val ∈ (⊥ : Submodule ℚ Input)
    rw [zeroCarrier_input]
    exact Submodule.zero_mem _
  domain p x := by
    change TensorDomainStructure.inputMap zeroCarrier [()] x.val ∈ (⊥ : Submodule ℚ Input)
    rw [zeroCarrier_input]
    exact Submodule.zero_mem _
  value p x := rfl

/-- The existing whole diagram-Hom equivalence constructs the native arrow
from original linear data and the just proved submodule/value conditions. -/
def zeroNative : model true ⟶ model false :=
  ObjectProperty.homMk ((TensorDomainStructure.diagramHomEquiv (model true).obj (model false).obj).symm zeroLinearArrow)

/-- The whole diagram classification returns every original linear datum,
including all relation/domain factors and partial values. -/
theorem zeroNative_whole_recovery : TensorDomainStructure.readLinearArrow zeroNative.hom = zeroLinearArrow :=
  (TensorDomainStructure.diagramHomEquiv (model true).obj (model false).obj).apply_symm_apply zeroLinearArrow

/-- The same identity family preserves all total/quantity data but has no
native specified-domain arrow between these independent endpoint models. -/
theorem identityNative_rejected :
    ¬ ∃ h : model true ⟶ model false, (h.hom.val ()).hom = (LinearMap.id : ℚ →ₗ[ℚ] ℚ) :=
  domain_identity_rejected

/-- The positive arrow retains its original zero carrier value; it does not
acquire an invertibility requirement from any total-category consumer. -/
theorem zeroNative_apply (s : Unit) (x : ℚ) : (zeroNative.hom.val s).hom x = 0 := rfl

namespace Proper

open Specified Specified.UnaryContextExample Specified.ChosenContextExamples

/-- The same original total context retains both original partial names. -/
def wideContext : Specified.Context UnaryContextExample.theory := {
  keep .p with
  partials := Set.univ
  partialInputs := fun _ s _ => ⟨s, rfl⟩
  partialOutput := fun _ => ⟨(), rfl⟩ }

/-- Dropping q while retaining p is a genuine declaration inclusion. -/
theorem inside : keep .p ≤ wideContext :=
  ⟨le_rfl, Set.Subset.rfl, Set.subset_univ _⟩

/-- The actual contexts differ on the original partial symbol q. -/
theorem proper_partial_names : Name.q ∈ wideContext.partials ∧ Name.q ∉ (keep .p).partials :=
  ⟨Set.mem_univ _, same_total_context_distinct_partial_values.2.1⟩

/-- Original identity representatives preserve the retained total trees and
both named partial diagrams in the larger context. -/
private theorem wide_supported : Specified.Supported (Specified.Interpretation.id UnaryContextExample.theory)
    wideContext wideContext where
  programs := {
    sorts := fun s => ⟨s, rfl⟩
    total := fun f => nomatch f
    quantity := fun q => nomatch q
    laws := fun l => nomatch l }
  relationNames r := nomatch r.val
  partialNames _ := Set.mem_univ _

/-- The larger context is closed for the original nonempty identification
family, its identity representatives and its original unit/composition trees. -/
def wideFamily : (choices false).ContextFamily := by
  refine ⟨fun _ => wideContext, ?_⟩
  refine ⟨fun _ => wide_supported, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨(fun f => nomatch f), (fun q => nomatch q)⟩
  · intro i m n f g; exact ⟨(fun f => nomatch f), (fun q => nomatch q)⟩
  · intro a; exact wide_supported
  · intro a; exact wide_supported
  · intro a; exact ⟨(fun f => nomatch f), (fun q => nomatch q)⟩

/-- The already existing retained family is properly contained in the
generated wide family, at every original theory index. -/
theorem familyInside : retainedContext ≤ wideFamily := fun _ => inside

/-- The original identification's partial-name support remains necessary;
changing its written partial name still excludes the retained family. -/
theorem wrong_identification_rejected :
    ¬ Nonempty {U : (choices true).ContextFamily // U.val = fun _ => keep .p} :=
  identification_detects_partial_name.2

/-- Add the two original partial names to the existing independent models
by native pullback; both names read the original whole-domain diagram. -/
def domainInterpretation : Specified.Interpretation UnaryContextExample.theory NativeGateExamples.Domains.theory where
  program := TensorTheory.Interpretation.identity UnaryContextExample.totalTheory
  relation r := nomatch r
  partialOp _ := ()
  relationInputs r := nomatch r
  partialInputs _ := List.map_id _
  partialOutput _ := rfl

/-- Each endpoint is a native pullback of its already independent original
domain model, rather than an image generated from a change. -/
def namedModel (large : Bool) : Specified.Models UnaryContextExample.theory scalars :=
  (Specified.pullback domainInterpretation scalars).obj (NativeGateExamples.Domains.model large)

/-- The existing positive whole-domain arrow keeps both original partial
names under native pullback. -/
def namedZero : namedModel true ⟶ namedModel false :=
  (Specified.pullback domainInterpretation scalars).map zeroNative

/-- The wider context is read through its original inclusion on all native
model data, keeping both original partial declarations. -/
def wideModel (large : Bool) : Specified.Models wideContext.selected scalars :=
  (Specified.pullback wideContext.inclusion scalars).obj (namedModel large)

/-- The actual zero arrow enters the larger closed-context fiber. -/
def wideZero : wideModel true ⟶ wideModel false :=
  (Specified.pullback wideContext.inclusion scalars).map namedZero

/-- Proper restriction retains p's actual submodule and entire value map. -/
def retainedModel (large : Bool) : Specified.Models (keep .p).selected scalars :=
  (Specified.Context.models inside scalars).obj (wideModel large)

/-- All specified preservation data are retained by the native context
functor, including noninvertibility of the original zero family. -/
def retainedZero : retainedModel true ⟶ retainedModel false :=
  (Specified.Context.models inside scalars).map wideZero

/-- An original zero partial domain stays zero under every typed native
input reindexing, because domainInputs is the actual linear equivalence. -/
private theorem pullback_domain_bot {P Q : Specified.Presentation ℚ}
    (i : Specified.Interpretation P Q) (R : CommAlgCat.{0} ℚ)
    (A : Specified.Models Q R) (p : P.Partial)
    (zero : A.obj.dom (i.partialOp p) = ⊥) :
    ((Specified.pullback i R).obj A).obj.dom p = ⊥ := by
  let j := i.substitution.mapScalars (algebraMap ℚ R)
  change (A.obj.dom (i.partialOp p)).comap
    (domainInputs A.obj.toTensorStructure j.onSort _ _ (j.partialInputs p)).toLinearMap = ⊥
  rw [zero, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot_of_injective
    (domainInputs A.obj.toTensorStructure j.onSort _ _ (j.partialInputs p)).injective

/-- The same actual input reindexings preserve a whole original domain. -/
private theorem pullback_domain_top {P Q : Specified.Presentation ℚ}
    (i : Specified.Interpretation P Q) (R : CommAlgCat.{0} ℚ)
    (A : Specified.Models Q R) (p : P.Partial)
    (whole : A.obj.dom (i.partialOp p) = ⊤) :
    ((Specified.pullback i R).obj A).obj.dom p = ⊤ := by
  let j := i.substitution.mapScalars (algebraMap ℚ R)
  change (A.obj.dom (i.partialOp p)).comap
    (domainInputs A.obj.toTensorStructure j.onSort _ _ (j.partialInputs p)).toLinearMap = ⊤
  rw [whole, Submodule.comap_top]

/-- The proper retained context still has the original whole source domain. -/
theorem retained_source_domain (p : (keep .p).partials) : (retainedModel true).obj.dom p = ⊤ := by
  apply pullback_domain_top (Specified.Context.between inside) scalars (wideModel true) p
  apply pullback_domain_top wideContext.inclusion scalars (namedModel true)
  apply pullback_domain_top domainInterpretation scalars (NativeGateExamples.Domains.model true)
  rfl

/-- The proper retained context still has the original zero target domain;
the specified-domain condition has not been changed to a whole-domain one. -/
theorem retained_target_domain (p : (keep .p).partials) : (retainedModel false).obj.dom p = ⊥ := by
  apply pullback_domain_bot (Specified.Context.between inside) scalars (wideModel false) p
  apply pullback_domain_bot wideContext.inclusion scalars (namedModel false)
  apply pullback_domain_bot domainInterpretation scalars (NativeGateExamples.Domains.model false)
  rfl

/-- The original all-H native restriction reads exactly the retained sort
component of the wider arrow, including its relation/domain/value maps. -/
theorem retainedZero_onSort (s) :
    retainedZero.hom.val s = wideZero.hom.val ((TensorTheory.Context.namesOfLE inside.1).val.onSort s) :=
  Specified.Context.models_onSort inside scalars wideZero s

end Proper

/- External tail draft for the single G3 source, not an independent module. -/

section AllCoefficients

universe u j h x

open Specified

variable {k : Type u} [CommRing k] {P : Specified.Presentation k}
  {U V : Specified.Context P} (inside : U ≤ V)
  {R S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- Actual scalar extension and original context restriction commute on
every native arrow, with the original χ on both independent endpoints. -/
theorem specified_allH_coefficient_context
    {A B : Specified.Models V.selected R} (H : A ⟶ B) :
    (Specified.Context.models inside R ⋙ Specified.coefficientChange U.selected b).map H ≫
        (eqToIso (Specified.Context.coefficientSquare inside b)).hom.app B =
      (eqToIso (Specified.Context.coefficientSquare inside b)).hom.app A ≫
        (Specified.coefficientChange V.selected b ⋙ Specified.Context.models inside S).map H :=
  (eqToIso (Specified.Context.coefficientSquare inside b)).hom.naturality H

variable {J : Type j} [Category.{h} J]
  (D : Specified.ChosenContextInterpretations.{u,j,h,x} k J)

/-- The actual family χ, constructed from original programs and specified
diagram names, is natural on every native H and not just invertible maps. -/
theorem specified_chosen_allH_chi (U : D.ContextFamily) {a c : J} (f : a ⟶ c)
    {A B : Specified.Models (U.val c).selected R} (H : A ⟶ B) :
    ((Specified.chosenFullCoefficientFamily D U).theoryPullback R f ⋙
        (Specified.chosenFullCoefficientFamily D U).coefficientChange b a).map H ≫
        ((Specified.chosenFullCoefficientFamily D U).interchange b f).hom.app B =
      ((Specified.chosenFullCoefficientFamily D U).interchange b f).hom.app A ≫
        ((Specified.chosenFullCoefficientFamily D U).coefficientChange b c ⋙
          (Specified.chosenFullCoefficientFamily D U).theoryPullback S f).map H :=
  (Specified.chosenFullCoefficientFamily D U).interchange_naturality b f H

/-- The coefficient/context square holds on the original whole context
category and every permitted representative, including their full native
relation, domain and partial-value maps. -/
theorem specified_chosen_coefficient_context_square {a c : J} (f : a ⟶ c) :
    Specified.chosenRepresentativeModels D f R ≫ Specified.chosenCoefficientChange D a b =
      Specified.chosenCoefficientChange D c b ≫ Specified.chosenRepresentativeModels D f S :=
  Specified.chosenCoefficientChange_representative D f b

end AllCoefficients

namespace Proper

open Specified Specified.UnaryContextExample Specified.ChosenContextExamples
open Opposite

/-- A nonidentity coefficient map extends the original rational data to two
independent scalar coordinates, with no flatness condition in its consumer. -/
def coefficientMap : scalars ⟶ CommAlgCat.of ℚ (ℚ × ℚ) :=
  CommAlgCat.ofHom (Algebra.ofId ℚ (ℚ × ℚ))

/-- The concrete zero arrow follows both actual coefficient/context paths,
retaining χ and the complete original proper-context partial domain. -/
theorem retainedZero_coefficient_context
    {R : CommAlgCat.{0} ℚ} (b : scalars ⟶ R) :
    (Specified.Context.models inside scalars ⋙ Specified.coefficientChange (keep .p).selected b).map wideZero ≫
        (eqToIso (Specified.Context.coefficientSquare inside b)).hom.app (wideModel false) =
      (eqToIso (Specified.Context.coefficientSquare inside b)).hom.app (wideModel true) ≫
        (Specified.coefficientChange wideContext.selected b ⋙ Specified.Context.models inside R).map wideZero :=
  specified_allH_coefficient_context inside b wideZero

/-- The proper closed family consumes the same original representative χ
over arbitrary coefficient algebras and every original model arrow. -/
theorem retained_allH_chi {R S : CommAlgCat.{0} ℚ} (b : R ⟶ S)
    {A B : Specified.Models (keep .p).selected R} (H : A ⟶ B) :
    ((Specified.chosenFullCoefficientFamily (choices false) retainedContext).theoryPullback R (𝟙 (⟨()⟩ : Discrete Unit)) ⋙
        (Specified.chosenFullCoefficientFamily (choices false) retainedContext).coefficientChange b ⟨()⟩).map H ≫
      ((Specified.chosenFullCoefficientFamily (choices false) retainedContext).interchange b (𝟙 (⟨()⟩ : Discrete Unit))).hom.app B =
    ((Specified.chosenFullCoefficientFamily (choices false) retainedContext).interchange b (𝟙 (⟨()⟩ : Discrete Unit))).hom.app A ≫
      ((Specified.chosenFullCoefficientFamily (choices false) retainedContext).coefficientChange b ⟨()⟩ ⋙
        (Specified.chosenFullCoefficientFamily (choices false) retainedContext).theoryPullback S (𝟙 (⟨()⟩ : Discrete Unit))).map H :=
  specified_chosen_allH_chi (D := choices false) (b := b) retainedContext (𝟙 (⟨()⟩ : Discrete Unit)) H

/-- The original larger closed family supplies its actual specified theory
functor; the raw example uses this same functor in every consumer. -/
def wideTheory := Specified.restrictedTheoryFunctor (choices false) wideFamily

/-- The independently chosen whole-domain source in the actual total mode. -/
def wideSource : TotalCategory (Specified.mixedSemantics wideTheory scalars) :=
  ⟨⟨()⟩, wideModel true⟩

/-- The independent zero-domain target in the same original-index family. -/
def wideTarget : TotalCategory (Specified.mixedSemantics wideTheory scalars) :=
  ⟨⟨()⟩, wideModel false⟩

/-- The original zero arrow enters the actual total category with the same
identity translation and the actual native theory-unit object transport. -/
def wideArrow : wideSource ⟶ wideTarget :=
  ⟨𝟙 _, wideZero ≫ eqToHom (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor
      ((Specified.mixedModels wideTheory scalars).map_id (op (⟨()⟩ : Discrete Unit))))
    (wideModel false)).symm⟩

/-- The existing inverse produces the full original raw mixed object from
the just constructed actual zero arrow, without adding an arrow field. -/
def wideMixed : Specified.TotalMixedGroupoid wideTheory scalars :=
  Specified.TotalMixedObject.ofArrow (Arrow.mk wideArrow)

/-- The whole raw object evaluates back to the original actual total arrow. -/
theorem wideMixed_recovers : wideMixed.toArrow = Arrow.mk wideArrow :=
  Specified.TotalMixedObject.toArrow_ofArrow _

/-- The proper original closed-context restriction acts on the same raw H
through the completed native all-object/all-comparison transport. -/
def properMixed : Specified.TotalMixedGroupoid
    (Specified.restrictedTheoryFunctor (choices false) retainedContext) scalars :=
  (Specified.mixedContextTransport (choices false) familyInside scalars).obj wideMixed

/-- The complete proper-context mixed arrow, rather than just its raw
point values, is the actual native total restriction of the original arrow. -/
theorem properMixed_recovers : properMixed.toArrow =
    (Specified.chosenModelRestriction (choices false) familyInside scalars).mapArrow.obj
      wideMixed.toArrow :=
  Specified.mixedContextTransport_arrow familyInside scalars wideMixed

/-- Every coefficient map transports the whole properly restricted mixed
object to its actual total arrow; no flatness or inverse-H premise is added. -/
theorem properMixed_coefficient_recovers {R : CommAlgCat.{0} ℚ} (b : scalars ⟶ R) :
    ((Specified.mixedCoefficientTransport
        (Specified.restrictedTheoryFunctor (choices false) retainedContext) b).obj properMixed).toArrow =
      (Specified.mixedTotalCoefficientChange
        (Specified.restrictedTheoryFunctor (choices false) retainedContext) b).mapArrow.obj
          properMixed.toArrow :=
  Specified.mixedCoefficientTransport_arrow _ b properMixed

/-- Every whole original comparison between such properly restricted raw
objects is retained by the coefficient transport's actual naturality cell. -/
theorem properMixed_allComparisons_coefficient {R : CommAlgCat.{0} ℚ} (b : scalars ⟶ R)
    {A B : Specified.TotalMixedGroupoid
      (Specified.restrictedTheoryFunctor (choices false) retainedContext) scalars} (f : A ⟶ B) :
    (Specified.totalMixedEquivalence
        (Specified.restrictedTheoryFunctor (choices false) retainedContext) R).functor.map
        ((Specified.mixedCoefficientTransport
          (Specified.restrictedTheoryFunctor (choices false) retainedContext) b).map f) ≫
        ((Specified.mixedTransport_naturality
          (Specified.mixedTotalCoefficientChange
            (Specified.restrictedTheoryFunctor (choices false) retainedContext) b)).app B).hom =
      ((Specified.mixedTransport_naturality
          (Specified.mixedTotalCoefficientChange
            (Specified.restrictedTheoryFunctor (choices false) retainedContext) b)).app A).hom ≫
        (mapChanges (Specified.mixedTotalCoefficientChange
          (Specified.restrictedTheoryFunctor (choices false) retainedContext) b)).map
          ((Specified.totalMixedEquivalence
            (Specified.restrictedTheoryFunctor (choices false) retainedContext) scalars).functor.map f) :=
  Specified.mixedCoefficientTransport_comparison _ b f

end Proper

end SHIGURE.SemanticChanges.TensorTheory.NativeContextExamples
