import Formal.SHIGURE.Part3.QuotientsSymmetry.QuotientCompletionBase
import Formal.SHIGURE.Part3.QuotientsSymmetry.WalkingSplitDiagramApi

/-! # All fixed quotient completions and all preserving sections

Chapter 9.3's fixed-quotient application of Definition 8.11: the comparison
condition determines both vertex components, and transport by the retained
identification recovers the missing section. This gives an equivalence with
the discrete groupoid of *all* preserving sections of the specified arrow.

## Implementation notes

Full faithfulness is proved from Equation (8.2), not assumed. Essential
surjectivity is witnessed by `sectionCompletion`. Normalization retains the
entire fixed natural isomorphism through an actual endpoint-fiber comparison.
-/

universe u v

noncomputable section

namespace SHIGURE.QuotientsSymmetry.WalkingSplit

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C] {S Q : C} (f : S ⟶ Q)

/-- At the source, (8.2) lets the fixed identification absorb the comparison when transporting a
section in §9.3. -/
theorem quotientComparison_source {D D' : FixedQuotientCompletion f} (β : D ⟶ D') :
    β.fst.iso.hom.app source ≫ (quotientSourceIso f D').hom =
      (quotientSourceIso f D).hom := by
  exact congrArg (fun e => e.hom.app QuotientVertex.source)
    (diagramCompletion_comparison quotientInclusion (quotientDiagram f) β)

/-- At the quotient vertex, (8.2) relates the two identifications used to start the transported
section at the fixed quotient. -/
theorem quotientComparison_target {D D' : FixedQuotientCompletion f} (β : D ⟶ D') :
    β.fst.iso.hom.app target ≫ (quotientTargetIso f D').hom =
      (quotientTargetIso f D).hom := by
  exact congrArg (fun e => e.hom.app QuotientVertex.target)
    (diagramCompletion_comparison quotientInclusion (quotientDiagram f) β)

/-- Every allowed comparison preserves the actual section readout.
Both the section square and the complete fixed-identification condition are used. -/
theorem completionSection_eq_of_comparison {D D' : FixedQuotientCompletion f}
    (β : D ⟶ D') : completionSection f D = completionSection f D' := by
  apply Subtype.ext
  apply (cancel_epi (quotientTargetIso f D).hom).1
  have ht : (quotientTargetIso f D).hom ≫ (quotientTargetIso f D').inv =
      β.fst.iso.hom.app target := by
    rw [← quotientComparison_target f β, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    (quotientTargetIso f D).hom ≫ (completionSection f D).val =
        D.fst.of.map s ≫ (quotientSourceIso f D).hom := by
      simp only [completionSection_val, Iso.hom_inv_id_assoc]
    _ = D.fst.of.map s ≫
        (β.fst.iso.hom.app source ≫ (quotientSourceIso f D').hom) := by
      rw [quotientComparison_source f β]
    _ = β.fst.iso.hom.app target ≫ D'.fst.of.map s ≫
        (quotientSourceIso f D').hom := by
      rw [← Category.assoc, β.fst.iso.hom.naturality s]
      exact Category.assoc _ _ _
    _ = ((quotientTargetIso f D).hom ≫ (quotientTargetIso f D').inv) ≫
        D'.fst.of.map s ≫ (quotientSourceIso f D').hom := by rw [ht]
    _ = (quotientTargetIso f D).hom ≫ (completionSection f D').val := by
      rw [completionSection_val, Category.assoc]

/-- The actual section readout on objects and every comparison on arrows.
The target groupoid is discrete because both fixed vertices are identified. -/
def completionSections : FixedQuotientCompletion f ⥤ Discrete (PreservingSection f) where
  obj D := Discrete.mk (completionSection f D)
  map β := Discrete.eqToHom (completionSection_eq_of_comparison f β)

/-- With the fixed quotient arrow retained, Equation (8.2) determines every
comparison uniquely. This proves discreteness rather than postulating it. -/
theorem quotientComparison_unique {D D' : FixedQuotientCompletion f}
    (β γ : D ⟶ D') : β = γ := by
  apply CategoricalPullback.hom_ext
  · apply Core.hom_ext
    apply diagramNatTrans_ext
    · apply (cancel_mono (quotientSourceIso f D').hom).1
      exact (quotientComparison_source f β).trans (quotientComparison_source f γ).symm
    · apply (cancel_mono (quotientTargetIso f D').hom).1
      exact (quotientComparison_target f β).trans (quotientComparison_target f γ).symm
  · exact Subsingleton.elim _ _

/-- Transport by the supplied fixed identification normalizes the whole
`J_split` diagram, including the missing section generator. -/
def quotientNormalizationIso (D : FixedQuotientCompletion f) :
    D.fst.of ≅ (sectionCompletion f (completionSection f D)).fst.of :=
  diagramNatIso D.fst.of (diagram (sectionSplitting f (completionSection f D)))
    (quotientSourceIso f D) (quotientTargetIso f D)
    (by simpa only [diagram_map_q] using quotientIdentification_naturality f D)
    (by
      rw [diagram_map_s]
      change D.fst.of.map s ≫ (quotientSourceIso f D).hom =
        (quotientTargetIso f D).hom ≫ (completionSection f D).val
      simp only [completionSection_val, Iso.hom_inv_id_assoc])

/-- Normalization retains the supplied original-state identification exactly. -/
@[simp] theorem quotientNormalizationIso_hom_app_source (D : FixedQuotientCompletion f) :
    (quotientNormalizationIso f D).hom.app source = (quotientSourceIso f D).hom :=
  diagramNatIso_hom_app_source _ _ _ _ _ _

/-- Normalization retains the supplied quotient-state identification exactly. -/
@[simp] theorem quotientNormalizationIso_hom_app_target (D : FixedQuotientCompletion f) :
    (quotientNormalizationIso f D).hom.app target = (quotientTargetIso f D).hom :=
  diagramNatIso_hom_app_target _ _ _ _ _ _

/-- Normalization preserves the full fixed natural identification,
not merely its object assignments. -/
theorem quotientNormalization_fixed (D : FixedQuotientCompletion f) :
    isoWhiskerLeft quotientInclusion (quotientNormalizationIso f D) ≪≫
      quotientIdentification f (sectionCompletion f (completionSection f D)) =
        quotientIdentification f D := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  cases x
  · change (quotientNormalizationIso f D).hom.app source ≫
        (quotientSourceIso f (sectionCompletion f (completionSection f D))).hom =
      (quotientSourceIso f D).hom
    rw [quotientNormalizationIso_hom_app_source, sectionCompletion_sourceIso]
    exact Category.comp_id _
  · change (quotientNormalizationIso f D).hom.app target ≫
        (quotientTargetIso f (sectionCompletion f (completionSection f D))).hom =
      (quotientTargetIso f D).hom
    rw [quotientNormalizationIso_hom_app_target, sectionCompletion_targetIso]
    exact Category.comp_id _

/-- Chapter 9.3 strictification is an actual comparison in Definition 8.11's
fiber: it retains the original complete fixed natural isomorphism. -/
def quotientNormalization (D : FixedQuotientCompletion f) :
    D ≅ sectionCompletion f (completionSection f D) := by
  refine CategoricalPullback.mkIso (Core.isoMk (quotientNormalizationIso f D))
    (eqToIso (Subsingleton.elim _ _)) ?_
  apply Core.hom_ext
  change (isoWhiskerLeft quotientInclusion (quotientNormalizationIso f D)).hom ≫
      (quotientIdentification f (sectionCompletion f (completionSection f D))).hom =
    (quotientIdentification f D).hom ≫ 𝟙 _
  rw [Category.comp_id]
  exact congrArg Iso.hom (quotientNormalization_fixed f D)

/-- Construct the unique comparison from equality of the recovered actual
sections. No comparison map or full-faithfulness certificate is an input. -/
def quotientComparisonOfSectionEq {D D' : FixedQuotientCompletion f}
    (h : completionSection f D = completionSection f D') : D ⟶ D' :=
  (quotientNormalization f D).hom ≫
    eqToHom (congrArg (sectionCompletion f) h) ≫ (quotientNormalization f D').inv

/-- All comparisons are recovered precisely: existence is equivalent to
agreement of the section readouts, and uniqueness is proved separately. -/
theorem quotientComparison_nonempty_iff (D D' : FixedQuotientCompletion f) :
    Nonempty (D ⟶ D') ↔ completionSection f D = completionSection f D' := by
  constructor
  · rintro ⟨β⟩
    exact completionSection_eq_of_comparison f β
  · intro h
    exact ⟨quotientComparisonOfSectionEq f h⟩

/-- The readout is fully faithful by the proved comparison recovery. -/
def completionSectionsFullyFaithful : (completionSections f).FullyFaithful where
  preimage β := quotientComparisonOfSectionEq f (Discrete.eq_of_hom β)
  map_preimage _ := Subsingleton.elim _ _
  preimage_map β := quotientComparison_unique f _ β

/-- Every preserving section is represented by its canonical split diagram.
Full faithfulness and essential surjectivity are both derived from the input arrow. -/
theorem completionSections_isEquivalence : (completionSections f).IsEquivalence := by
  let ff := completionSectionsFullyFaithful f
  exact
    { faithful := ff.faithful
      full := ff.full
      essSurj := ⟨fun t => ⟨sectionCompletion f t.as,
        ⟨eqToIso (congrArg Discrete.mk (completionSection_sectionCompletion f t.as))⟩⟩⟩ }

/-- Canonical strict completions as a functor. The object retains precisely
`S`, `Q`, the specified arrow `f`, and the supplied preserving section. -/
def strictSectionCompletions : Discrete (PreservingSection f) ⥤ FixedQuotientCompletion f :=
  Discrete.functor (sectionCompletion f)

/-- The strictification comparison is natural on every completion comparison;
uniqueness follows from the full fixed-identification condition. -/
def quotientNormalizationNatIso :
    𝟭 (FixedQuotientCompletion f) ≅ completionSections f ⋙ strictSectionCompletions f :=
  NatIso.ofComponents (quotientNormalization f)
    (fun _ => quotientComparison_unique f _ _)

/-- Reading a canonical strict completion recovers exactly the supplied section,
naturally on the entire discrete section groupoid. -/
def strictSectionCompletionReadoutIso :
    strictSectionCompletions f ⋙ completionSections f ≅ 𝟭 (Discrete (PreservingSection f)) :=
  NatIso.ofComponents
    (fun t => eqToIso (congrArg Discrete.mk (completionSection_sectionCompletion f t.as)))
    (fun _ => Subsingleton.elim _ _)

/-- Chapter 9.3 fixed quotient-arrow application: the full non-strict
completion groupoid is equivalent to all preserving sections, discretely.
The forward functor reads the actual transported section; the inverse creates
its canonical strict diagram. Both comparisons are explicitly constructed. -/
def fixedQuotientCompletionEquivalence :
    FixedQuotientCompletion f ≌ Discrete (PreservingSection f) where
  functor := completionSections f
  inverse := strictSectionCompletions f
  unitIso := quotientNormalizationNatIso f
  counitIso := strictSectionCompletionReadoutIso f
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Public readout API of the equivalence: its forward object is the section
conjugated by the original fixed-identification components. -/
theorem fixedQuotientCompletionEquivalence_obj (D : FixedQuotientCompletion f) :
    ((fixedQuotientCompletionEquivalence f).functor.obj D).as = completionSection f D := rfl

end SHIGURE.QuotientsSymmetry.WalkingSplit
