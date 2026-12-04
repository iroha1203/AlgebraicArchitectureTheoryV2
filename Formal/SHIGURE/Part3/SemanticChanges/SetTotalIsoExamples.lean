import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalTotal

/-! # Actual nonidentity theory comparisons and a noninvertible state map

Existing primitive-free theories and Boolean models provide independent
inputs. A genuine sort-swapping theory isomorphism and a Boolean carrier
equivalence yield an actual total isomorphism. The same invertible base with
a constant state map is not an isomorphism, by independent Mono cancellation.
-/
noncomputable section
namespace SHIGURE.SemanticChanges.SetTotalIsoExamples
open CategoryTheory PrimitiveCarrierExamples PrimitiveHorizontalBasicExamples

/-- The original primitive-free theory has two genuinely different sorts. -/
abbrev booleanTheory := theory Bool

/-- The independent original model has Boolean carriers at both sorts. -/
abbrev booleanModel : Model booleanTheory := boolModel Bool

/-- The original actual total object retains this theory and its independent model. -/
abbrev booleanTotal : TotalModel := TotalModel.ofModel booleanTheory booleanModel

/-- Swap the two actual sorts using the already defined primitive-free interpretation. -/
abbrev swapInterpretation : Interpretation booleanTheory booleanTheory :=
  sortInterpretation Bool.not

/-- Swapping twice is equivalent to the original identity in the actual quotient of interpretations. -/
private theorem swap_twice_equivalent :
    (swapInterpretation.comp swapInterpretation).Equivalent
      (Interpretation.identity booleanTheory) := by
  apply Interpretation.Equivalent.of_translation (by
    funext s
    exact Bool.not_not s)
  apply Translation.Equivalent.of_primitives
  · intro op
    cases op <;> rename_i symbol <;> exact nomatch symbol
  · intro symbol
    exact nomatch symbol
  · intro symbol
    exact nomatch symbol

/-- A nonidentity isomorphism of the original quotient category of theories. -/
def theorySwap : booleanTheory ≅ booleanTheory where
  hom := Theory.ofInterpretation swapInterpretation
  inv := Theory.ofInterpretation swapInterpretation
  hom_inv_id := by
    rw [Theory.ofInterpretation_comp, ← Theory.ofInterpretation_id]
    exact (Theory.ofInterpretation_eq_iff _ _).2 swap_twice_equivalent
  inv_hom_id := by
    rw [Theory.ofInterpretation_comp, ← Theory.ofInterpretation_id]
    exact (Theory.ofInterpretation_eq_iff _ _).2 swap_twice_equivalent

/-- The theory comparison is nonidentity independently of its later state comparison. -/
theorem theorySwap_nonidentity : theorySwap.hom ≠ 𝟙 booleanTheory := by
  intro same
  have h := (Theory.ofInterpretation_eq_iff swapInterpretation
    (Interpretation.identity booleanTheory)).1 same
  exact Bool.false_ne_true (congrFun h.onSort_eq false).symm

/-- Independent raw carrier maps give genuine primitive-preserving changes on the original models. -/
def rawChange (r : Interpretation booleanTheory booleanTheory) (f : Bool → Bool) :
    PrimitiveModelMap r booleanModel booleanModel :=
  ⟨fun _ => f, {
    total := fun symbol => nomatch symbol
    relation := fun symbol => nomatch symbol
    partialDomain := fun symbol => nomatch symbol
    partialValue := fun symbol => nomatch symbol
    quantity := fun symbol => nomatch symbol }⟩

/-- An ordinary actual model map on the independently specified Boolean carriers. -/
def carrierHom (f : Bool → Bool) : booleanModel ⟶ booleanModel :=
  ObjectProperty.homMk {
    onSort := fun _ => f
    total_comm := fun symbol => nomatch symbol
    relation_mem := fun symbol => nomatch symbol
    partial_mem := fun symbol => nomatch symbol
    partial_comm := fun symbol => nomatch symbol
    quantity_comm := fun symbol => nomatch symbol }

/-- The chosen carrier equivalence is an actual state isomorphism along the nonidentity theory swap. -/
def stateIso (e : Bool ≃ Bool) :
    booleanModel ≅ (Theory.modelPullback theorySwap.hom).obj booleanModel where
  hom := (rawChange swapInterpretation e).toModelHom
  inv := ObjectProperty.homMk {
    onSort := fun _ => e.symm
    total_comm := fun symbol => nomatch symbol
    relation_mem := fun symbol => nomatch symbol
    partial_mem := fun symbol => nomatch symbol
    partial_comm := fun symbol => nomatch symbol
    quantity_comm := fun symbol => nomatch symbol }
  hom_inv_id := by
    apply Model.hom_ext
    intro s x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply Model.hom_ext
    intro s x
    exact e.apply_symm_apply x

/-- Both endpoint comparisons are specified before the generic total isomorphism is assembled. -/
def endpointData (e : Bool ≃ Bool) :
    TotalEndpointIso setTheorySemantics booleanTotal booleanTotal :=
  ⟨theorySwap, stateIso e⟩

/-- The generic construction supplies an actual total isomorphism from independent input data. -/
def positiveIso (e : Bool ≃ Bool) : booleanTotal ≅ booleanTotal := (endpointData e).toIso

/-- Its entire theory hom is the original nonidentity swap. -/
theorem positiveIso_base (e : Bool ≃ Bool) :
    TotalModel.theory (positiveIso e).hom = theorySwap.hom := rfl

/-- At every actual sort and point the whole original carrier equivalence is retained. -/
theorem positiveIso_state (e : Bool ≃ Bool) (s x : Bool) :
    (TotalModel.state (positiveIso e).hom).hom.onSort s x = e x := rfl

/-- The independent Boolean negation fixture is a carrier equivalence at each sort. -/
def carrierNegation : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- A nonidentity carrier comparison accompanies the independently nonidentity theory comparison. -/
theorem positiveIso_not_point :
    (TotalModel.state (positiveIso carrierNegation).hom).hom.onSort false false = true := rfl

/-- The negative total arrow has the same invertible base and a constant state family. -/
def collapse : booleanTotal ⟶ booleanTotal :=
  (rawChange swapInterpretation (fun _ => false)).toTotalHom

/-- The state-collapsing arrow still has precisely the original nonidentity base isomorphism. -/
theorem collapse_base : TotalModel.theory collapse = theorySwap.hom := rfl

/-- Distinct actual input points define independent vertical probes in the existing fiber inclusion. -/
def probe (b : Bool) : booleanTotal ⟶ booleanTotal :=
  (HasFibers.ι (p := TotalModel.projection) booleanTheory).map (carrierHom (fun _ => b))

/-- Both independently chosen probes become equal after the state-collapsing arrow. -/
private theorem probes_collapse : probe false ≫ collapse = probe true ≫ collapse := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
  simp only [eqToHom_refl, Category.comp_id]

/-- The two original probes are distinct in the actual total category. -/
private theorem probes_distinct : probe false ≠ probe true := by
  intro same
  have maps : carrierHom (fun _ => false) = carrierHom (fun _ => true) :=
    HasFibers.Fib.hom_ext (p := TotalModel.projection) same
  exact Bool.false_ne_true (congrArg (fun k => k.hom.onSort false false) maps)

/-- An invertible theory component alone does not make a total semantic change invertible. -/
theorem collapse_not_isIso : ¬ IsIso collapse := by
  intro h
  letI : IsIso collapse := h
  exact probes_distinct ((cancel_mono collapse).1 probes_collapse)

end SHIGURE.SemanticChanges.SetTotalIsoExamples
