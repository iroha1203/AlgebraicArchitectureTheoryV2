import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedQuotientCompletion
import Formal.SHIGURE.Part3.QuotientsSymmetry.Chapter9QuotientExamples

/-! # Operational tests of the fixed quotient completion equivalence

The positive system has four states, a nonidentity operation, a two-state
quotient, and two distinct preserving sections. The negative system is
Chapter 9.3's transposition with its one-point quotient. Thus neither
existence nor uniqueness of a section is hidden in the completion definition.
-/

namespace SHIGURE.QuotientsSymmetry.FixedQuotientExamples

open CategoryTheory WalkingSplit

/-- A four-state operational system whose visible bit flips while a hidden
representative bit is retained. The observation is the visible bit. -/
abbrev system : UnarySystem Unit Bool where
  State := Bool × Bool
  operation _ x := (!x.1, x.2)
  observe := Prod.fst

/-- The visible two-state quotient retains the nonidentity flip operation. -/
abbrev quotientSystem : UnarySystem Unit Bool where
  State := Bool
  operation _ := Bool.not
  observe := id

/-- The genuine, noninjective operational quotient forgets the representative bit. -/
def quotientMap : system ⟶ quotientSystem where
  toFun := Prod.fst
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- Choosing either fixed hidden bit preserves both the operation and observation. -/
def chosenSection (b : Bool) : PreservingSection quotientMap :=
  ⟨{ toFun := fun x => (x, b)
     operation_comm := fun _ _ => rfl
     observe_comm := fun _ => rfl }, by
    apply UnarySystem.Hom.ext
    rfl⟩

/-- The two semantic sections differ on an actual quotient state. -/
theorem sections_distinct : chosenSection false ≠ chosenSection true := by
  intro h
  have he := congrArg (fun t : PreservingSection quotientMap => t.val.toFun false) h
  have hb := congrArg Prod.snd he
  cases hb

/-- The positive operational quotient is surjective and genuinely collapses states. -/
theorem quotient_surjective_noninjective :
    Function.Surjective quotientMap.toFun ∧ ¬ Function.Injective quotientMap.toFun := by
  constructor
  · intro x
    exact ⟨(x, false), rfl⟩
  · intro h
    have he := h (show quotientMap.toFun (false, false) =
        quotientMap.toFun (false, true) from rfl)
    have hb := congrArg Prod.snd he
    cases hb

/-- Both preserving representative choices occur as full diagram completions. -/
theorem completion_exists_for_each_section (b : Bool) :
    ∃ D : FixedQuotientCompletion quotientMap,
      completionSection quotientMap D = chosenSection b :=
  ⟨sectionCompletion quotientMap (chosenSection b), completionSection_sectionCompletion _ _⟩

/-- Distinct preserving representative choices are distinct isomorphism
classes in the full non-strict completion groupoid. -/
theorem no_comparison_between_sections :
    IsEmpty (sectionCompletion quotientMap (chosenSection false) ⟶
      sectionCompletion quotientMap (chosenSection true)) := by
  refine ⟨fun β => ?_⟩
  have h := completionSection_eq_of_comparison quotientMap β
  simp only [completionSection_sectionCompletion] at h
  exact sections_distinct h

/-- Toggling the unobserved representative bit preserves the actual system. -/
def hiddenFlip : system ≅ system where
  hom :=
    { toFun := fun x => (x.1, !x.2)
      operation_comm := fun _ _ => rfl
      observe_comm := fun _ => rfl }
  inv :=
    { toFun := fun x => (x.1, !x.2)
      operation_comm := fun _ _ => rfl
      observe_comm := fun _ => rfl }
  hom_inv_id := by
    apply UnarySystem.Hom.ext
    funext x
    exact Prod.ext rfl (Bool.not_not x.2)
  inv_hom_id := by
    apply UnarySystem.Hom.ext
    funext x
    exact Prod.ext rfl (Bool.not_not x.2)

/-- The quotient forgets the bit changed by the nonidentity source component.
Naturality is checked on every path of the fixed quotient subdiagram. -/
def quotientHiddenFlip : quotientDiagram quotientMap ≅ quotientDiagram quotientMap :=
  NatIso.ofComponents
    (fun x => match x with
      | .source => hiddenFlip
      | .target => Iso.refl quotientSystem)
    (by
      intro x y p
      cases p with
      | nil =>
        change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
      | cons p e =>
        cases e
        cases p with
        | nil =>
          apply UnarySystem.Hom.ext
          rfl
        | cons p e => cases e)

/-- This completion retains the false-section diagram but uses the actual
hidden-bit automorphism as its fixed source identification. -/
noncomputable def twistedCompletion : FixedQuotientCompletion quotientMap :=
  SHIGURE.ConstrainedChanges.diagramCompletionObj quotientInclusion
    (quotientDiagram quotientMap)
    (diagram (sectionSplitting quotientMap (chosenSection false)))
    (eqToIso (quotientRestriction_eq
      (sectionSplitting quotientMap (chosenSection false))) ≪≫ quotientHiddenFlip)

/-- The non-strict completion has the same diagram, including the false section. -/
theorem twistedCompletion_underlying_diagram :
    twistedCompletion.fst.of =
      (sectionCompletion quotientMap (chosenSection false)).fst.of := rfl

/-- The retained source identification is the hidden-bit flip. -/
theorem twistedCompletion_sourceIso :
    quotientSourceIso quotientMap twistedCompletion = hiddenFlip := by
  apply Iso.ext
  change (eqToHom (quotientRestriction_eq
    (sectionSplitting quotientMap (chosenSection false)))).app QuotientVertex.source ≫
      hiddenFlip.hom = hiddenFlip.hom
  simp only [eqToHom_app, eqToHom_refl, Category.id_comp]

/-- The fixed identification is genuinely nonidentity on an actual source state. -/
theorem twistedCompletion_sourceIso_ne_refl :
    quotientSourceIso quotientMap twistedCompletion ≠ Iso.refl system := by
  rw [twistedCompletion_sourceIso]
  intro h
  have he := congrArg (fun i : system ≅ system => i.hom.toFun (false, false)) h
  have hb := congrArg Prod.snd he
  cases hb

/-- The retained quotient-state identification is the identity. -/
theorem twistedCompletion_targetIso :
    quotientTargetIso quotientMap twistedCompletion = Iso.refl quotientSystem := by
  apply Iso.ext
  change (eqToHom (quotientRestriction_eq
    (sectionSplitting quotientMap (chosenSection false)))).app QuotientVertex.target ≫
      𝟙 quotientSystem = 𝟙 quotientSystem
  simp only [eqToHom_app, eqToHom_refl, Category.id_comp]

/-- Reading the actual supplied identification changes the representative
choice from false to true, even though the underlying diagram is unchanged. -/
theorem twistedCompletion_readout :
    completionSection quotientMap twistedCompletion = chosenSection true := by
  apply Subtype.ext
  rw [completionSection_val, twistedCompletion_targetIso, twistedCompletion_sourceIso]
  change 𝟙 quotientSystem ≫
    (diagram (sectionSplitting quotientMap (chosenSection false))).map s ≫
      hiddenFlip.hom = (chosenSection true).val
  rw [Category.id_comp, diagram_map_s]
  apply UnarySystem.Hom.ext
  rfl

/-- The primitive diagram section reads false at the concrete quotient state,
while the transported section reads true at that same state. -/
theorem twistedCompletion_actual_values :
    (twistedCompletion.fst.of.map s).toFun false = (false, false) ∧
      (completionSection quotientMap twistedCompletion).val.toFun false = (false, true) := by
  constructor
  · change ((diagram (sectionSplitting quotientMap (chosenSection false))).map s).toFun
      false = (false, false)
    rw [diagram_map_s]
    rfl
  · rw [twistedCompletion_readout]
    rfl

/-- The entire fixed identification forbids a comparison to the unchanged
false-section completion, despite equality of their underlying diagrams. -/
theorem twistedCompletion_no_false_comparison :
    IsEmpty (twistedCompletion ⟶ sectionCompletion quotientMap (chosenSection false)) := by
  refine ⟨fun β => ?_⟩
  have h := completionSection_eq_of_comparison quotientMap β
  rw [twistedCompletion_readout, completionSection_sectionCompletion] at h
  exact sections_distinct h.symm

/-- Normalization supplies an actual comparison to the true-section completion. -/
noncomputable def twistedCompletion_true_comparison :
    twistedCompletion ⟶ sectionCompletion quotientMap (chosenSection true) :=
  quotientComparisonOfSectionEq quotientMap
    (twistedCompletion_readout.trans (completionSection_sectionCompletion _ _).symm)

/-- Example 9.9's actual operational quotient has no non-strict completion:
the readout would supply an operation-preserving section of the transposition. -/
theorem swap_no_completion : IsEmpty (FixedQuotientCompletion SwapExample.quotientMap) := by
  refine ⟨fun D => ?_⟩
  exact SwapExample.no_preserving_section.false
    (completionSection SwapExample.quotientMap D)

/-- Emptiness of the state set is allowed: the empty unary system has its
identity section and hence its actual fixed quotient completion. -/
abbrev emptySystem : UnarySystem Unit Bool where
  State := Empty
  operation _ := id
  observe := Empty.elim

/-- The theorem includes the empty-state operational instance without an
inhabitedness premise. -/
theorem empty_completion_exists : Nonempty (FixedQuotientCompletion (𝟙 emptySystem)) := by
  exact ⟨sectionCompletion (𝟙 emptySystem) ⟨𝟙 emptySystem, Category.id_comp _⟩⟩

end SHIGURE.QuotientsSymmetry.FixedQuotientExamples
