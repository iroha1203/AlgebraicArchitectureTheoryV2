import Formal.SHIGURE.Part7.LocalReconstruction.RelativeOutputFields
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeStrictification

/-! # Admission and the actual change of a reconstructed rule record (§22.3)

## Implementation notes

First restrict the raw reading, including its action on comparison words.
The inverse tests the same membership bit on the assembled output. Its
strict round trip gives the comparison with the actual forgetful functor
by whiskering. This supplies the input of Construction 8.8 without
assuming a comparison of solution categories or any lifting of changes.
-/

noncomputable section

universe u v w z r s t h k

namespace SHIGURE.Reconstruction.Relative.RuleFields

open CategoryTheory CategoryTheory.Functor ConstrainedChanges SemanticChanges

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
  (d : RuleFields.{u,v,w,z} R) (Q : AdmissibleData R)

/-- The rule table uses the raw groupoid built before admission. -/
local instance outputGroupoid : Groupoid.{z} (d.labels.Data S.outputType) :=
  d.answerGroupoid

/-- The same groupoid at the output of the table syntax. -/
local instance viewGroupoid : Groupoid.{z} ((d.labels.view Q).rules.Data S.outputType) :=
  d.answerGroupoid

/-- Preservation and reflection for *all* raw records and their comparison functor. -/
theorem membership (x : R.Data S.outputType) :
    x ∈ Q S.outputType ↔ d.reading.obj x ∈ (d.labels.view Q).predicates S.outputType :=
  d.labels.admitted Q d.reading (fun _ => rfl) x

/-- Comparison words in the given presentation satisfy precisely the original
relations under the constructed primitive reading. -/
theorem relations (P : RulePresentation.{u,v,w,k} R) :
    RelationsSound P ↔ ∀ (x y : FreeRuleGroupoid P.graph) (f g : x ⟶ y),
      P.relation f g → (d.labels.words Q d.reading (fun _ => rfl) P.graph).map f =
        (d.labels.words Q d.reading (fun _ => rfl) P.graph).map g :=
  @Labels.relations_iff S R d.labels Q _ _ d.reading (fun _ => rfl) d.readingIsEquivalence.faithful P

/-- The full groupoid on answers passing the independent output predicate. -/
abbrev Admitted := AdmissibleGroupoid (d.labels.view Q).rules (d.labels.view Q).predicates

/-- The actual restriction of the primitive reading, retaining all comparisons. -/
def admittedReading : AdmissibleGroupoid R Q ⥤ d.Admitted Q :=
  d.labels.restrict Q d.reading (fun _ => rfl)

/-- Each admitted comparison is read by the constructed raw reading. -/
theorem read_map {x y : AdmissibleGroupoid R Q} (f : x ⟶ y) :
    ((d.admittedReading Q).map f).hom = d.reading.map f.hom := rfl

/-- All Hom sets and all admitted objects are recovered, even for rules
whose defined applications need not preserve admissibility. -/
instance admittedReadingIsEquivalence : (d.admittedReading Q).IsEquivalence :=
  @Labels.isEquivalence S R d.labels Q _ _ d.reading (fun _ => rfl)
    d.readingIsEquivalence.full d.readingIsEquivalence.faithful

/-- Return a local record after checking the independently queried membership. -/
def returnRecord : d.Admitted Q ⥤ AdmissibleGroupoid R Q where
  obj x := ⟨d.assembly.obj x.obj, x.property⟩
  map f := ObjectProperty.homMk (d.assembly.map f.hom)
  map_id x := ObjectProperty.hom_ext _ (d.assembly.map_id x.obj)
  map_comp f g := ObjectProperty.hom_ext _ (d.assembly.map_comp f.hom g.hom)

/-- The component at the admitted endpoint is the equality on the raw names. -/
def restore : d.admittedReading Q ⋙ d.returnRecord Q ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _
    (eqToIso ((d.labels.data S.outputType).symm_apply_apply x.obj))) (by
      intro x y f
      apply ObjectProperty.hom_ext
      change d.assembly.map (d.reading.map f.hom) ≫
        eqToHom ((d.labels.data S.outputType).symm_apply_apply y.obj) =
        eqToHom ((d.labels.data S.outputType).symm_apply_apply x.obj) ≫ f.hom
      rw [show d.assembly.map (d.reading.map f.hom) =
        eqToHom ((d.labels.data S.outputType).symm_apply_apply x.obj) ≫ f.hom ≫
          eqToHom ((d.labels.data S.outputType).symm_apply_apply y.obj).symm from
            ReadingFunctor.map d.fullyFaithful _ (d.labels.data _).symm_apply_apply f.hom]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

variable {C : Type r} [Category.{s} C] {D : Type t} [Category.{h} D]
  (Φ : AdmissibleGroupoid R Q ⥤ ChangeGroupoid C) (N : C ≌ D)

/-- Read the change of the actual assembled rule record, retaining all state maps. -/
def actual : d.Admitted Q ⥤ ChangeGroupoid D :=
  d.returnRecord Q ⋙ Φ ⋙ mapChanges N.functor

/-- The square with the given forgetful functor follows from record recovery. -/
def forgetComparison : d.admittedReading Q ⋙ d.actual Q Φ N ≅ Φ ⋙ mapChanges N.functor :=
  isoWhiskerRight (d.restore Q) (Φ ⋙ mapChanges N.functor)

/-- The derived square supplies the fixed identification and the equivalence
of the two expanded endpoint groupoids of Construction 8.8. -/
theorem fixed_records (p : EndpointChoice) (a : ModelGroupoid C) :
    (Expanded.fixed (d.admittedReading Q) N.functor (d.forgetComparison Q Φ N) p a).IsEquivalence :=
  Expanded.isEquivalence (d.admittedReading Q) p a N (d.forgetComparison Q Φ N)

end SHIGURE.Reconstruction.Relative.RuleFields
