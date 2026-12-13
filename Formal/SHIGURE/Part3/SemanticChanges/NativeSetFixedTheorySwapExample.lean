import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryChanges
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalBasicExamples

/-! # Nonidentity theory comparisons preserving a nonempty fixed carrier

The shared sort is `none` and the two variable sorts are `some false`
and `some true`. The original theory swap fixes the shared sort and
exchanges the variable sorts. It supplies both theory components of a
comparison of the actual identity change. The prescribed shared carrier
has two points and its state map is the identity.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheorySwapExample

open CategoryTheory PrimitiveCarrierExamples PrimitiveHorizontalBasicExamples
open NativeSetFixedTheory

/-- The swap example for Construction 7.5 uses a single shared sort with no primitive symbols. -/
abbrev K := signature Unit
/-- A theory with three sorts and no Laws supplies one fixed sort and two interchangeable variable
sorts for the comparison in Theorem 7.6. -/
abbrev T := theory (Option Bool)
/-- The Boolean carrier on the sole shared sort lets the example test the fixed identity condition
of Construction 7.5 on both values. -/
abbrev data : Structure K := (PrimitiveCarrierExamples.source Bool).obj

/-- The one fixed sort is included at the original third sort. -/
def fixedNames : Subsignature K T.signature :=
  ⟨{ onSort := fun _ => none
     onTotal := fun n => nomatch n
     onRel := fun n => nomatch n
     onPartial := fun n => nomatch n
     onQuantity := fun n => nomatch n
     totalArity := fun n => nomatch n
     relInputs := fun n => nomatch n
     partialArity := fun n => nomatch n
     quantityArity := fun n => nomatch n }, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _
      cases a
      cases b
      rfl
    all_goals intro x; exact nomatch x⟩

/-- The inclusion `fixedNames` marks `none` as the shared sort of Construction 7.5 in the three-sort
theory. -/
abbrev P : ClosedFixedTheory K := ⟨T, fixedNames⟩

/-- Swap the original two variable names and retain the fixed one. -/
def swapSort : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

/-- With no primitive symbols or Laws to translate, `swapSort` gives the interpretation used for
both theory components in the example of Theorem 7.6. -/
abbrev swapInterpretation : Interpretation T T := sortInterpretation swapSort

/-- For a source without primitive symbols, reduce equivalence of interpretations to their sort maps
to check the swap in Theorem 7.6. -/
private theorem bare_equivalent {F G : Theory}
    [IsEmpty F.signature.Total] [IsEmpty F.signature.Rel] [IsEmpty F.signature.Partial]
    [IsEmpty F.signature.Quantity] (a b : Interpretation F G) (sorts : a.onSort = b.onSort) :
    a.Equivalent b := by
  apply Interpretation.Equivalent.of_translation sorts
  apply Translation.Equivalent.of_primitives
  · intro op
    cases op <;> rename_i name <;> exact isEmptyElim name
  · intro name
    exact isEmptyElim name
  · intro name
    exact isEmptyElim name

/-- Use the swap's action on `none` and the symbol-free shared signature to verify the fixed
triangle of Construction 7.5. -/
private theorem swap_fixed_triangle :
    P.names.val.ambientHom ≫ Theory.ofInterpretation swapInterpretation = P.names.val.ambientHom := by
  unfold SignatureNames.ambientHom
  rw [Theory.ofInterpretation_comp]
  apply (Theory.ofInterpretation_eq_iff _ _).2
  refine @bare_equivalent K.emptyTheory T
    ⟨fun n => nomatch n⟩ ⟨fun n => nomatch n⟩ ⟨fun n => nomatch n⟩ ⟨fun n => nomatch n⟩ _ _ ?_
  rfl

/-- The genuine nonidentity theory isomorphism in the actual shared fixed theory category. -/
def swapArrow : P ⟶ P :=
  ClosedFixedTheory.Hom.mk (Theory.ofInterpretation swapInterpretation) swap_fixed_triangle

/-- Apply Boolean double negation to the variable names to give the inverse theory component in the
comparison of Theorem 7.6. -/
private theorem swap_twice : swapArrow ≫ swapArrow = 𝟙 P := by
  apply ClosedFixedTheory.Hom.ext
  change Theory.ofInterpretation swapInterpretation ≫ Theory.ofInterpretation swapInterpretation = 𝟙 T
  rw [Theory.ofInterpretation_comp, ← Theory.ofInterpretation_id]
  apply (Theory.ofInterpretation_eq_iff _ _).2
  refine @bare_equivalent T T
    ⟨fun n => nomatch n⟩ ⟨fun n => nomatch n⟩ ⟨fun n => nomatch n⟩ ⟨fun n => nomatch n⟩ _ _ ?_
  funext s
  cases s with
  | none => rfl
  | some b => exact congrArg some (Bool.not_not b)

/-- Both theory comparison arrows are the same involutive variable-sort swap. -/
def theorySwap : P ≅ P := ⟨swapArrow, swapArrow, swap_twice, swap_twice⟩

/-- The original quotient theory arrow is distinguishable by its action on an actual variable name. -/
theorem theorySwap_ne_id : theorySwap.hom ≠ 𝟙 P := by
  intro equal
  have sorts := congrArg (fun v : P ⟶ P => Theory.sortMap (ClosedFixedTheory.Hom.theoryHom v)) equal
  have point := congrFun sorts (some false)
  change some true = some false at point
  exact Bool.noConfusion (Option.some.inj point)

/-- Assign Bool to the fixed sort and Unit to both variable sorts so exchanging the variables
preserves carriers in Theorem 7.6. -/
private def carrier : Option Bool → Type
  | none => Bool
  | some _ => Unit

/-- Equip the chosen carriers with the unique primitive data of the symbol-free, lawless theory for
the comparison in Theorem 7.6. -/
private def carrierModel : Model T :=
  ⟨{ carrier := carrier
     total f := nomatch f
     relation r := nomatch r
     partialDomain p := nomatch p
     partialValue p := nomatch p
     quantity q := nomatch q }, fun name => nomatch name⟩

/-- The independent Set model has the prescribed Boolean carrier and singleton variable carriers. -/
def model : P.fixedModels data :=
  ⟨carrierModel, by
    refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
    · funext n; exact nomatch n
    · funext n; exact nomatch n
    · funext n; exact nomatch n
    · exact Function.hfunext (by rfl) (fun n _ _ => nomatch n)
    · funext n; exact nomatch n⟩

/-- Use pointwise carrier equalities to construct the two state maps of the swap in Theorem 7.6 on
this symbol-free theory. -/
private def carrierMap {A B : Model T}
    (same : ∀ s, A.obj.carrier s = B.obj.carrier s) : A ⟶ B :=
  ObjectProperty.homMk {
    onSort := fun s x => cast (same s) x
    total_comm := fun n => nomatch n
    relation_mem := fun n => nomatch n
    partial_mem := fun n => nomatch n
    partial_comm := fun n => nomatch n
    quantity_comm := fun n => nomatch n }

/-- Pull the prescribed model back along the variable-sort exchange to obtain the target of the
state isomorphism in Theorem 7.6. -/
private abbrev swappedModel := (ClosedFixedTheory.pullback data theorySwap.hom).obj model

/-- Use the common singleton variable carrier and unchanged Boolean sort to supply both directions
of the state comparison in Theorem 7.6. -/
private theorem carrier_swap (s : Option Bool) : carrier s = carrier (swapSort s) := by
  cases s <;> rfl

/-- The actual swapped pullback uses identity on the common fixed Boolean carrier. -/
def stateSwap : model ≅ swappedModel where
  hom := FixedModel.Hom.mk (carrierMap carrier_swap) (fun _ _ => rfl)
  inv := FixedModel.Hom.mk (carrierMap fun s => (carrier_swap s).symm) (fun _ _ => rfl)
  hom_inv_id := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    cases s <;> rfl
  inv_hom_id := by
    apply FixedModel.Hom.ext
    apply Model.hom_ext
    intro s x
    cases s <;> rfl

/-- In this instance of Setup 7.1, the identity functor admits every theory arrow preserving the
shared signature, including the swap. -/
abbrev idx : ClosedFixedTheory K ⥤ ClosedFixedTheory K := 𝟭 _

/-- The three-sort theory and its model with fixed Boolean carrier form the common endpoint of the
change in Construction 7.4. -/
abbrev totalPoint : TotalCategory (semantics idx data) := ⟨P, model⟩

/-- The identity at `totalPoint` gives a change in Construction 7.4 whose two endpoint comparisons
can both use the same nonidentity theory swap. -/
abbrev identityChange : Arrow (TotalCategory (semantics idx data)) :=
  Arrow.mk (𝟙 totalPoint)

/-- Independent raw theory and state isomorphisms supply both actual comparison equations. -/
def inputComparison : TotalComparison (semantics idx data) (𝟙 totalPoint) (𝟙 totalPoint) := by
  let e : TotalEndpointIso (semantics idx data) totalPoint totalPoint := ⟨theorySwap, stateSwap⟩
  let d : TotalComparisonData (semantics idx data) totalPoint totalPoint totalPoint totalPoint := ⟨e, e⟩
  refine ⟨d, (d.square_iff _ _).2 ?_⟩
  change e.toHom ≫ 𝟙 totalPoint = 𝟙 totalPoint ≫ e.toHom
  simp only [Category.comp_id, Category.id_comp]

/-- This original identity change has raw Construction 7.5 data in the full fixed theory bridge. -/
def originalRaw : RawChange idx data := (rawArrowEquiv idx data).symm identityChange

/-- Use the raw arrow equivalence's round trip at the identity change to transport the actual swap
square into the comparison of Theorem 7.6. -/
private def rawObjectIso : (rawEvaluation idx data).obj originalRaw ≅ ⟨identityChange⟩ :=
  eqToIso (congrArg Core.mk ((rawArrowEquiv idx data).apply_symm_apply identityChange))

/-- Read the actual independently formed square into the original raw theory-changing comparison type. -/
def rawSwapComparison : Comparison idx data originalRaw originalRaw :=
  (comparisonEquiv idx data originalRaw originalRaw).symm
    (rawObjectIso.hom ≫ ((totalComparisonChangeHomEquiv (semantics idx data) _ _) inputComparison) ≫
      rawObjectIso.inv)

/-- Recover the whole original actual swap square from the raw variable-family comparison. -/
theorem rawSwapComparison_roundtrip :
    rawObjectIso.inv ≫ comparisonEquiv idx data originalRaw originalRaw rawSwapComparison ≫
        rawObjectIso.hom =
      (totalComparisonChangeHomEquiv (semantics idx data) _ _) inputComparison := by
  unfold rawSwapComparison
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The generated actual square recovers the two whole theory swaps in the forward and inverse data. -/
theorem comparison_readback :
    ((totalComparisonChangeHomEquiv (semantics idx data) _ _).symm
      ((totalComparisonChangeHomEquiv (semantics idx data) _ _) inputComparison)).val =
      ⟨⟨theorySwap, stateSwap⟩, ⟨theorySwap, stateSwap⟩⟩ := by
  rw [Equiv.symm_apply_apply]
  rfl

/-- Both actual base components really are nonidentity at the original theory index. -/
theorem comparison_both_nonidentity :
    inputComparison.toArrowIso.hom.left.base ≠ 𝟙 P ∧
      inputComparison.toArrowIso.hom.right.base ≠ 𝟙 P :=
  ⟨theorySwap_ne_id, theorySwap_ne_id⟩

/-- The forward state comparison fixes both points on the shared carrier. -/
theorem comparison_shared (x : Bool) :
    (FixedModel.Hom.modelHom inputComparison.toArrowIso.hom.left.fiber).hom.onSort none x = x := rfl

end SHIGURE.SemanticChanges.NativeSetFixedTheorySwapExample
