import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRules
import Formal.SHIGURE.Part3.ConstrainedChanges.RuleTransport

/-! # Comparisons of the independent rule records (Theorem 22.5)

The input functor on raw records is the reading of primitive components.
It can retain arbitrary independent witness and parameter comparisons.
The semantic predicate is read separately from the declared generating
graph. The comparison on actual records uses all the arrows of the
permitted full subcategory. The last part also transports every declared
comparison word, including its inverses and defining relations.

## Implementation notes

Transport the primitive predicates along a reversible renaming of each kind of data,
then use the specified category of record comparisons. Restricting a comparison to its
state action would erase changes of witnesses that are visible in Theorem 22.5.
-/

noncomputable section

universe u v w z t

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S}

namespace Labels

variable (d : Labels R) (Q : AdmissibleData R)

/-- Pull local soundness of the rules back along a map reflecting membership. This verifies
the reverse implication under renaming. -/
private theorem transport_sound {T : RuleData.{u,v} S} (U : AdmissibleData R)
    (V : AdmissibleData T) (f : RuleMap R T)
    (mem : ∀ i x, x ∈ U i ↔ f.onData i x ∈ V i)
    (h : LocallySound T V) : LocallySound R U := by
  intro r p x hd hx
  apply (mem _ _).mpr
  rw [f.interpret_comm]
  exact h r _ _ _ fun i => (mem _ _).mp (hx i)

/-- Soundness is a test on the primitive rule applications. It can fail on
either side, and no soundness assumption is needed to read a record. -/
theorem sound_iff : LocallySound R Q ↔ LocallySound (d.view Q).rules (d.view Q).predicates :=
  ⟨transport_sound _ _ (d.assemble Q) (fun _ _ => Iff.rfl),
    transport_sound _ _ (d.read Q) (d.admissible_iff Q)⟩

variable [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{z} (d.Data S.outputType)]
  (F : R.Data S.outputType ⥤ d.Data S.outputType)
  (objects : ∀ x, F.obj x = d.data S.outputType x)

/-- The raw comparison structure is independent of all the local predicates. -/
local instance : Groupoid.{z} ((d.view Q).rules.Data S.outputType) :=
  inferInstanceAs (Groupoid.{z} (d.Data S.outputType))

include objects in
/-- Equation (22.5) holds for the actual underlying comparison functor. -/
theorem admitted (x : R.Data S.outputType) :
    x ∈ Q S.outputType ↔ F.obj x ∈ (d.view Q).predicates S.outputType := by
  rw [objects]
  exact d.admissible_iff Q _ x

/-- The functor on independent admissible records, with all their comparisons. -/
def restrict :
    AdmissibleGroupoid R Q ⥤ AdmissibleGroupoid (d.view Q).rules (d.view Q).predicates where
  obj x := ⟨F.obj x.obj,(d.admitted Q F objects x.obj).mp x.property⟩
  map f := ObjectProperty.homMk (F.map f.hom)
  map_id x := ObjectProperty.hom_ext _ (F.map_id x.obj)
  map_comp f g := ObjectProperty.hom_ext _ (F.map_comp f.hom g.hom)

/-- Reading a comparison preserves the very same component maps. -/
theorem restrict_map {x y : AdmissibleGroupoid R Q} (h : x ⟶ y) :
    ((d.restrict Q F objects).map h).hom = F.map h.hom := rfl

/-- Invert the reading of comparisons without changing the specified endpoints. -/
def fullyFaithful [F.Full] [F.Faithful] : (d.restrict Q F objects).FullyFaithful where
  preimage f := ObjectProperty.homMk (F.preimage f.hom)
  map_preimage f := ObjectProperty.hom_ext _ (F.map_preimage f.hom)
  preimage_map f := ObjectProperty.hom_ext _ (F.preimage_map f.hom)

/-- Every admissible local object assembles to an independently admissible
record. All comparisons are recovered by the raw Hom correspondence. -/
theorem isEquivalence [F.Full] [F.Faithful] : (d.restrict Q F objects).IsEquivalence where
  faithful := (d.fullyFaithful Q F objects).faithful
  full := (d.fullyFaithful Q F objects).full
  essSurj := ⟨fun y => by
    obtain ⟨x,hx⟩ := (d.data S.outputType).surjective y.obj
    have eq : F.obj x = y.obj := (objects x).trans hx
    have h := (d.admitted Q F objects x).mpr (eq.symm ▸ y.property)
    exact ⟨⟨x,h⟩,⟨ObjectProperty.isoMk _ (eqToIso eq)⟩⟩⟩

/-- The object component on a defined expression is the result of
evaluating its local rule tree. -/
def evaluated (x : RuleCandidate R S.outputType) :
    F.obj x.eval ≅ (d.candidates Q S.outputType x).eval :=
  eqToIso ((objects x.eval).trans (d.evaluate Q x).symm)

variable (G : RuleComparisonGraph.{u,v,w,t} R)

/-- The declared generating edges, evaluated on the local rule trees.
The generator names are retained even if they have identical meanings. -/
def generators : RuleVertex G ⥤q d.Data S.outputType where
  obj x := (d.candidates Q S.outputType x.candidate).eval
  map {x y} h := (d.evaluated Q F objects x.candidate).inv ≫ F.map (G.meaning h) ≫
    (d.evaluated Q F objects y.candidate).hom

/-- Evaluate words in the local generating comparisons. -/
def words : FreeRuleGroupoid G ⥤ d.Data S.outputType :=
  Quiver.FreeGroupoid.lift (d.generators Q F objects G)

/-- Commutativity extends from primitive generators to arbitrary comparison
words by the free-groupoid induction of Chapter 8. -/
theorem comparison {x y : FreeRuleGroupoid G} (h : x ⟶ y) :
    F.map (G.freeEvaluation.map h) ≫ (d.evaluated Q F objects y.as.candidate).hom =
      (d.evaluated Q F objects x.as.candidate).hom ≫ (d.words Q F objects G).map h := by
  refine free_groupoid_naturality (G.freeEvaluation ⋙ F) (d.words Q F objects G)
    (fun a => d.evaluated Q F objects a.as.candidate) ?_ h
  intro a b f
  change F.map (G.freeEvaluation.map ((Quiver.FreeGroupoid.of (RuleVertex G)).map f)) ≫ _ =
    _ ≫ (d.words Q F objects G).map ((Quiver.FreeGroupoid.of (RuleVertex G)).map f)
  rw [show G.freeEvaluation.map ((Quiver.FreeGroupoid.of (RuleVertex G)).map f) =
    G.meaning f from free_lift_map_generator G.prefunctor f]
  rw [show (d.words Q F objects G).map ((Quiver.FreeGroupoid.of (RuleVertex G)).map f) =
    (d.generators Q F objects G).map f from free_lift_map_generator _ f]
  change F.map (G.meaning f) ≫ _ = (d.evaluated Q F objects a.candidate).hom ≫
    (d.evaluated Q F objects a.candidate).inv ≫ F.map (G.meaning f) ≫ _
  rw [Iso.hom_inv_id_assoc]

/-- Equality of comparison words is reflected, including the generating
relations and all their compositional consequences. -/
theorem comparison_iff [F.Faithful] {x y : FreeRuleGroupoid G} (p q : x ⟶ y) :
    (d.words Q F objects G).map p = (d.words Q F objects G).map q ↔
      G.freeEvaluation.map p = G.freeEvaluation.map q := by
  rw [← cancel_epi (d.evaluated Q F objects x.as.candidate).hom,
    ← d.comparison Q F objects G, ← d.comparison Q F objects G,
    cancel_mono, F.map_injective.eq_iff]

/-- Keep precisely the declared relations, even when they are unsound. -/
theorem relations_iff [F.Faithful] (P : RulePresentation.{u,v,w,t} R) :
    RelationsSound P ↔ ∀ (x y : FreeRuleGroupoid P.graph) (f g : x ⟶ y),
      P.relation f g →
        (d.words Q F objects P.graph).map f = (d.words Q F objects P.graph).map g := by
  exact ⟨fun h x y f g r => (d.comparison_iff Q F objects P.graph f g).mpr (h x y f g r),
    fun h x y f g r => (d.comparison_iff Q F objects P.graph f g).mp (h x y f g r)⟩

/-- For a sound presentation the original relations descend to the local comparison functor. -/
def syntaxReading [F.Faithful] (P : RulePresentation.{u,v,w,t} R) (h : RelationsSound P) :
    SyntaxGroupoid P ⥤ d.Data S.outputType :=
  CategoryTheory.Quotient.lift P.relation (d.words Q F objects P.graph)
    ((d.relations_iff Q F objects P).mp h)

end Labels

end SHIGURE.Reconstruction.Relative
