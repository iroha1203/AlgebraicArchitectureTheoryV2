import Formal.SHIGURE.Part3.QuotientsSymmetry.WalkingSplit
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase

/-! # Reading every preserving section from a fixed quotient completion

Chapter 9.3's fixed quotient-arrow case of Definition 8.11. Both vertex
identifications and the quotient square are retained in the actual
`DiagramCompletion`, including when a state object is empty.

## Implementation notes

The section is conjugated by the supplied fixed natural isomorphism. Replacing
this isomorphism by an equality of objects would lose the non-strict input.
The canonical completion uses the path presentation's quotient restriction;
no equivalence or full-faithfulness certificate is supplied by the caller.
-/

universe u v

noncomputable section

namespace SHIGURE.QuotientsSymmetry.WalkingSplit

open CategoryTheory SHIGURE.ConstrainedChanges

variable {C : Type u} [Category.{v} C] {S Q : C} (f : S ⟶ Q)

/-- Chapter 9.3: the full non-strict completion groupoid with both vertices and
its quotient arrow fixed, using Definition 8.11's actual comparison condition. -/
abbrev FixedQuotientCompletion := DiagramCompletion quotientInclusion (quotientDiagram f)

/-- Read the entire fixed natural identification, retaining both components
and naturality on the quotient arrow. -/
def quotientIdentification (D : FixedQuotientCompletion f) :
    quotientInclusion ⋙ D.fst.of ≅ quotientDiagram f :=
  fixedIdentification quotientInclusion (quotientDiagram f) D

/-- The source component of the identification in Definition 8.11 transports the output of the
section in §9.3 to the fixed state object. -/
def quotientSourceIso (D : FixedQuotientCompletion f) : D.fst.of.obj source ≅ S :=
  (quotientIdentification f D).app QuotientVertex.source

/-- The inverse target component of the identification in Definition 8.11 takes a fixed quotient
input to the section in §9.3. -/
def quotientTargetIso (D : FixedQuotientCompletion f) : D.fst.of.obj target ≅ Q :=
  (quotientIdentification f D).app QuotientVertex.target

/-- Naturality of the retained fixed identification gives the quotient square. -/
theorem quotientIdentification_naturality (D : FixedQuotientCompletion f) :
    D.fst.of.map q ≫ (quotientTargetIso f D).hom =
      (quotientSourceIso f D).hom ≫ f := by
  simpa only [Functor.comp_map, quotientInclusion, quotientDiagram, Paths.lift_toPath]
    using (quotientIdentification f D).hom.naturality
      (Quiver.Hom.toPath QuotientEdge.q)

/-- Chapter 9.3's actual section readout: transport the missing section arrow
by the two supplied fixed identifications. The split equation is derived from
the shape Law and the fixed quotient square. -/
def completionSection (D : FixedQuotientCompletion f) : PreservingSection f :=
  ⟨(quotientTargetIso f D).inv ≫ D.fst.of.map s ≫ (quotientSourceIso f D).hom, by
    rw [Category.assoc, Category.assoc, ← quotientIdentification_naturality f D,
      ← Category.assoc (D.fst.of.map s), ← D.fst.of.map_comp, section_q,
      D.fst.of.map_id, Category.id_comp, Iso.inv_hom_id]⟩

/-- The section readout is the transported primitive section, with no
additional representative choice. -/
theorem completionSection_val (D : FixedQuotientCompletion f) :
    (completionSection f D).val =
      (quotientTargetIso f D).inv ≫ D.fst.of.map s ≫ (quotientSourceIso f D).hom := rfl

/-- The quotient part of a canonical split diagram agrees with the specified
fixed quotient diagram on all paths, rather than only at the vertices. -/
theorem quotientRestriction_eq (Z : Splitting C) :
    quotientInclusion ⋙ diagram Z = quotientDiagram Z.q := by
  refine Paths.ext_functor (by funext x; cases x <;> rfl) ?_
  intro x y e
  cases e
  simpa only [Functor.comp_map, quotientInclusion, quotientDiagram, Paths.lift_toPath,
    eqToHom_refl, Category.id_comp, Category.comp_id] using diagram_map_q Z

/-- Build the strict split diagram of an actual preserving section. -/
def sectionSplitting (t : PreservingSection f) : Splitting C :=
  ⟨S, Q, f, t.val, t.property⟩

/-- Every preserving section gives an actual Definition 8.11 completion.
The canonical fixed identification is the identity on both fixed vertices. -/
def sectionCompletion (t : PreservingSection f) : FixedQuotientCompletion f :=
  diagramCompletionObj quotientInclusion (quotientDiagram f)
    (diagram (sectionSplitting f t)) (eqToIso (quotientRestriction_eq (sectionSplitting f t)))

/-- On each fixed vertex the canonical identification has identity component.
The normal form removes transport along the path-functor equality. -/
@[simp] theorem sectionCompletion_identification_app (t : PreservingSection f)
    (x : QuotientShape) :
    (quotientIdentification f (sectionCompletion f t)).hom.app x =
      eqToHom (by cases x <;> rfl) := by
  change (eqToHom (quotientRestriction_eq (sectionSplitting f t))).app x = _
  cases x <;> simp only [eqToHom_app, eqToHom_refl] <;> rfl

/-- On the source vertex the canonical fixed isomorphism is the identity. -/
@[simp] theorem sectionCompletion_sourceIso (t : PreservingSection f) :
    quotientSourceIso f (sectionCompletion f t) = Iso.refl S := by
  apply Iso.ext
  exact sectionCompletion_identification_app f t QuotientVertex.source

/-- On the quotient vertex the canonical fixed isomorphism is the identity. -/
@[simp] theorem sectionCompletion_targetIso (t : PreservingSection f) :
    quotientTargetIso f (sectionCompletion f t) = Iso.refl Q := by
  apply Iso.ext
  exact sectionCompletion_identification_app f t QuotientVertex.target

/-- The canonical construction recovers the supplied preserving section
exactly, including the actual semantic arrow. -/
@[simp] theorem completionSection_sectionCompletion (t : PreservingSection f) :
    completionSection f (sectionCompletion f t) = t := by
  apply Subtype.ext
  rw [completionSection_val, sectionCompletion_targetIso, sectionCompletion_sourceIso]
  change 𝟙 Q ≫ (diagram (sectionSplitting f t)).map s ≫ 𝟙 S = t.val
  rw [Category.id_comp, diagram_map_s]
  exact Category.comp_id t.val

end SHIGURE.QuotientsSymmetry.WalkingSplit
