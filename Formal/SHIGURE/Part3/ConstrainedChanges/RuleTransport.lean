import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules

/-! # Coefficient and declaration transport of rule evaluations

The transport part of Definition 8.1 and Proposition 8.2. Maps are specified
on primitive data, comparison generators and their relations. Naturality
on arbitrary comparison words is derived by free-groupoid and quotient
descent, rather than supplied as a field of a completeness certificate.
-/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
  [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]

/-- The same-symbol comparison-graph transport of Definition 8.1. Its
object action is generated recursively by the primitive `RuleMap`. -/
structure RuleComparisonMap (f : RuleMap R R')
    (G : RuleComparisonGraph R) (G' : RuleComparisonGraph R') where
  onGenerator : ∀ {x y}, G.Edge x y → G'.Edge (f.candidate x) (f.candidate y)

/-- Quiver map for Definition 8.1. The rule map transports candidate vertices and the given
generator assignment supplies the edges for the free groupoid lift. -/
def RuleComparisonMap.prefunctor {f : RuleMap R R'}
    {G : RuleComparisonGraph R} {G' : RuleComparisonGraph R'}
    (g : RuleComparisonMap f G G') : RuleVertex G ⥤q RuleVertex G' where
  obj x := ⟨f.candidate x.candidate⟩
  map e := g.onGenerator e

/-- Transport of every comparison word, including inverses. -/
def RuleComparisonMap.freeFunctor {f : RuleMap R R'}
    {G : RuleComparisonGraph R} {G' : RuleComparisonGraph R'}
    (g : RuleComparisonMap f G G') : FreeRuleGroupoid G ⥤ FreeRuleGroupoid G' :=
  Quiver.freeGroupoidFunctor g.prefunctor

/-- Definition 8.1's requirement that the specified relations transport
to relations on the corresponding symbols. The quotient equality allows
their stated composite consequences as well. -/
def PreservesRuleRelations {f : RuleMap R R'}
    (P : RulePresentation R) (P' : RulePresentation R')
    (g : RuleComparisonMap f P.graph P'.graph) : Prop :=
  ∀ (x y : FreeRuleGroupoid P.graph) (a b : x ⟶ y), P.relation a b →
    (CategoryTheory.Quotient.functor P'.relation).map (g.freeFunctor.map a) =
      (CategoryTheory.Quotient.functor P'.relation).map (g.freeFunctor.map b)

/-- The syntax-side coefficient or declaration transport is constructed
from the comparison generators and their preserved relations. -/
def syntaxTransport {f : RuleMap R R'} (P : RulePresentation R) (P' : RulePresentation R')
    (g : RuleComparisonMap f P.graph P'.graph) (h : PreservesRuleRelations P P' g) :
    SyntaxGroupoid P ⥤ SyntaxGroupoid P' :=
  CategoryTheory.Quotient.lift P.relation
    (g.freeFunctor ⋙ CategoryTheory.Quotient.functor P'.relation) h

/-- Compatibility of primitive comparison meanings with transport. It
mentions only generators; wordwise naturality is a derived theorem. -/
def GeneratorTransportSound {f : RuleMap R R'}
    {G : RuleComparisonGraph R} {G' : RuleComparisonGraph R'}
    (g : RuleComparisonMap f G G') (F : R.Data S.outputType ⥤ R'.Data S.outputType)
    (objects : ∀ x, F.obj x = f.onData S.outputType x) : Prop :=
  ∀ {x y} (e : G.Edge x y),
    F.map (G.meaning e) ≫ eqToHom ((objects y.eval).trans (f.eval_candidate y).symm) =
      eqToHom ((objects x.eval).trans (f.eval_candidate x).symm) ≫
        G'.meaning (g.onGenerator e)

/-- The semantic transport preserves independently imposed admissibility. -/
def admissibleTransport (Q : AdmissibleData R) (Q' : AdmissibleData R')
    (F : R.Data S.outputType ⥤ R'.Data S.outputType)
    (preserves : ∀ x, x ∈ Q S.outputType → F.obj x ∈ Q' S.outputType) :
    AdmissibleGroupoid R Q ⥤ AdmissibleGroupoid R' Q' :=
  (show ObjectProperty (R'.Data S.outputType) from Q' S.outputType).lift
    ((show ObjectProperty (R.Data S.outputType) from Q S.outputType).ι ⋙ F)
    (fun x => preserves x.obj x.property)

/-- Projection API for restricting a semantic functor to admissible records:
the original object action is retained. -/
@[simp]
theorem admissibleTransport_obj_obj (Q : AdmissibleData R) (Q' : AdmissibleData R')
    (F : R.Data S.outputType ⥤ R'.Data S.outputType)
    (preserves : ∀ x, x ∈ Q S.outputType → F.obj x ∈ Q' S.outputType)
    (x : AdmissibleGroupoid R Q) :
    ((admissibleTransport Q Q' F preserves).obj x).obj = F.obj x.obj := rfl

/-- Projection API for restricting a semantic functor: every original
comparison is mapped by its original semantic arrow action. -/
@[simp]
theorem admissibleTransport_map_hom (Q : AdmissibleData R) (Q' : AdmissibleData R')
    (F : R.Data S.outputType ⥤ R'.Data S.outputType)
    (preserves : ∀ x, x ∈ Q S.outputType → F.obj x ∈ Q' S.outputType)
    {x y : AdmissibleGroupoid R Q} (f : x ⟶ y) :
    ((admissibleTransport Q Q' F preserves).map f).hom = F.map f.hom := rfl

/-- Generator lemma for Proposition 8.2. Evaluation of a positive one-edge word reduces to the
original assignment, supplying the generator case of transport naturality. -/
theorem free_lift_map_generator {V D : Type*} [Quiver V] [Groupoid D]
    (A : V ⥤q D) {x y : V} (e : x ⟶ y) :
    (Quiver.FreeGroupoid.lift A).map ((Quiver.FreeGroupoid.of V).map e) = A.map e := by
  change (Paths.lift (Quiver.Symmetrify.lift A)).map e.toPosPath = A.map e
  exact Paths.lift_toPath (Quiver.Symmetrify.lift A) e.toPos

/-- Extension lemma for Proposition 8.2. Given component isomorphisms, uniqueness of the free
groupoid lift extends the generator squares to comparison words with inverses. -/
theorem free_groupoid_naturality {V D : Type*} [Quiver V] [Groupoid D]
    (A B : Quiver.FreeGroupoid V ⥤ D) (components : ∀ x, A.obj x ≅ B.obj x)
    (generators : ∀ {x y : V} (e : x ⟶ y),
      A.map ((Quiver.FreeGroupoid.of V).map e) ≫ (components ⟨y⟩).hom =
        (components ⟨x⟩).hom ≫ B.map ((Quiver.FreeGroupoid.of V).map e))
    {x y : Quiver.FreeGroupoid V} (e : x ⟶ y) :
    A.map e ≫ (components y).hom = (components x).hom ≫ B.map e := by
  let transported := A.copyObj B.obj components
  have on_generators :
      Quiver.FreeGroupoid.of V ⋙q transported.toPrefunctor =
        Quiver.FreeGroupoid.of V ⋙q B.toPrefunctor := by
    refine Prefunctor.ext
      (F := Quiver.FreeGroupoid.of V ⋙q transported.toPrefunctor)
      (G := Quiver.FreeGroupoid.of V ⋙q B.toPrefunctor) (fun _ => rfl) ?_
    intro x y edge
    change (components ⟨x⟩).inv ≫
        A.map ((Quiver.FreeGroupoid.of V).map edge) ≫ (components ⟨y⟩).hom =
      B.map ((Quiver.FreeGroupoid.of V).map edge)
    rw [generators edge]
    simp only [Iso.inv_hom_id_assoc]
  have equal : transported = B :=
    (Quiver.FreeGroupoid.lift_unique _ transported on_generators).trans
      (Quiver.FreeGroupoid.lift_unique _ B rfl).symm
  have natural := (A.isoCopyObj B.obj components).hom.naturality e
  change A.map e ≫ (components y).hom =
    (components x).hom ≫ transported.map e at natural
  have map_equal := Functor.congr_hom equal e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at map_equal
  rw [map_equal] at natural
  exact natural

/-- Proposition 8.2 on all free comparison words: the primitive
comparison transport squares extend through composition and inverse. -/
theorem freeEvaluation_transport {f : RuleMap R R'}
    {G : RuleComparisonGraph R} {G' : RuleComparisonGraph R'}
    (g : RuleComparisonMap f G G') (F : R.Data S.outputType ⥤ R'.Data S.outputType)
    (objects : ∀ x, F.obj x = f.onData S.outputType x)
    (sound : GeneratorTransportSound g F objects)
    {x y : FreeRuleGroupoid G} (e : x ⟶ y) :
    F.map (G.freeEvaluation.map e) ≫
        eqToHom ((objects y.as.candidate.eval).trans (f.eval_candidate y.as.candidate).symm) =
      eqToHom ((objects x.as.candidate.eval).trans (f.eval_candidate x.as.candidate).symm) ≫
        G'.freeEvaluation.map (g.freeFunctor.map e) := by
  let A := G.freeEvaluation ⋙ F
  let B := g.freeFunctor ⋙ G'.freeEvaluation
  let components : ∀ x : FreeRuleGroupoid G, A.obj x ≅ B.obj x := fun x =>
    eqToIso ((objects x.as.candidate.eval).trans (f.eval_candidate x.as.candidate).symm)
  apply free_groupoid_naturality A B components ?_ e
  intro x y edge
  change F.map (G.freeEvaluation.map ((Quiver.FreeGroupoid.of (RuleVertex G)).map edge)) ≫
      (components ⟨y⟩).hom =
    (components ⟨x⟩).hom ≫ G'.freeEvaluation.map
      (g.freeFunctor.map ((Quiver.FreeGroupoid.of (RuleVertex G)).map edge))
  rw [show G.freeEvaluation.map ((Quiver.FreeGroupoid.of (RuleVertex G)).map edge) =
      G.meaning edge from free_lift_map_generator G.prefunctor edge]
  rw [show g.freeFunctor.map ((Quiver.FreeGroupoid.of (RuleVertex G)).map edge) =
      (Quiver.FreeGroupoid.of (RuleVertex G')).map (g.onGenerator edge) from
        free_lift_map_generator (g.prefunctor ⋙q Quiver.FreeGroupoid.of (RuleVertex G')) edge]
  rw [show G'.freeEvaluation.map
      ((Quiver.FreeGroupoid.of (RuleVertex G')).map (g.onGenerator edge)) =
      G'.meaning (g.onGenerator edge) from
        free_lift_map_generator G'.prefunctor (g.onGenerator edge)]
  exact sound edge

/-- Proposition 8.2: the quotient evaluation is naturally compatible
with each coefficient or declaration transport. The components come from
the recursively proved equality of candidate evaluations. -/
def evaluationTransportIso {f : RuleMap R R'}
    (P : RulePresentation R) (P' : RulePresentation R')
    (Q : AdmissibleData R) (Q' : AdmissibleData R')
    (localSound : LocallySound R Q) (localSound' : LocallySound R' Q')
    (relations : RelationsSound P) (relations' : RelationsSound P')
    (g : RuleComparisonMap f P.graph P'.graph) (h : PreservesRuleRelations P P' g)
    (F : R.Data S.outputType ⥤ R'.Data S.outputType)
    (objects : ∀ x, F.obj x = f.onData S.outputType x)
    (preserves : ∀ x, x ∈ Q S.outputType → F.obj x ∈ Q' S.outputType)
    (sound : GeneratorTransportSound g F objects) :
    evaluationFunctor P Q localSound relations ⋙ admissibleTransport Q Q' F preserves ≅
      syntaxTransport P P' g h ⋙ evaluationFunctor P' Q' localSound' relations' :=
  NatIso.ofComponents
    (fun x => ObjectProperty.isoMk
      (show ObjectProperty (R'.Data S.outputType) from Q' S.outputType)
      (eqToIso ((objects x.as.as.candidate.eval).trans
        (f.eval_candidate x.as.as.candidate).symm)))
    (by
      rintro ⟨x⟩ ⟨y⟩ arrow
      refine Quot.inductionOn arrow ?_
      intro word
      apply ObjectProperty.hom_ext
      exact freeEvaluation_transport g F objects sound word)

/-- Coherence API for Definition 8.1: specified unit and composite
comparison words become natural when their naturality equations are
among the designated quotient relations. -/
theorem quotient_comparison_naturality {P : RulePresentation R}
    {T : Type u} [Category.{v} T] (F G : T ⥤ FreeRuleGroupoid P.graph)
    (components : ∀ x, F.obj x ⟶ G.obj x)
    (relations : ∀ {x y} (e : x ⟶ y),
      P.relation (F.map e ≫ components y) (components x ≫ G.map e)) :
    ∀ {x y} (e : x ⟶ y),
      (CategoryTheory.Quotient.functor P.relation).map (F.map e) ≫
          (CategoryTheory.Quotient.functor P.relation).map (components y) =
        (CategoryTheory.Quotient.functor P.relation).map (components x) ≫
          (CategoryTheory.Quotient.functor P.relation).map (G.map e) := by
  intro x y e
  rw [← (CategoryTheory.Quotient.functor P.relation).map_comp,
    ← (CategoryTheory.Quotient.functor P.relation).map_comp]
  exact CategoryTheory.Quotient.sound P.relation (relations e)

/-- Definition 8.1's unit and composite comparison words descend to
actual natural isomorphisms of syntax transports. Naturality is required
only as a designated relation on raw comparison words, and is then
proved on every quotient arrow. -/
def quotientTransportIso (P : RulePresentation R) (P' : RulePresentation R')
    (F G : FreeRuleGroupoid P.graph ⥤ FreeRuleGroupoid P'.graph)
    (hF : ∀ (x y : FreeRuleGroupoid P.graph) (a b : x ⟶ y), P.relation a b →
      (CategoryTheory.Quotient.functor P'.relation).map (F.map a) =
        (CategoryTheory.Quotient.functor P'.relation).map (F.map b))
    (hG : ∀ (x y : FreeRuleGroupoid P.graph) (a b : x ⟶ y), P.relation a b →
      (CategoryTheory.Quotient.functor P'.relation).map (G.map a) =
        (CategoryTheory.Quotient.functor P'.relation).map (G.map b))
    (words : ∀ x, F.obj x ⟶ G.obj x)
    (naturalityRelation : ∀ {x y : FreeRuleGroupoid P.graph} (a : x ⟶ y),
      P'.relation (F.map a ≫ words y) (words x ≫ G.map a)) :
    CategoryTheory.Quotient.lift P.relation
        (F ⋙ CategoryTheory.Quotient.functor P'.relation) hF ≅
      CategoryTheory.Quotient.lift P.relation
        (G ⋙ CategoryTheory.Quotient.functor P'.relation) hG :=
  NatIso.ofComponents
    (fun x => asIso ((CategoryTheory.Quotient.functor P'.relation).map (words x.as)))
    (by
      rintro ⟨x⟩ ⟨y⟩ arrow
      refine Quot.inductionOn arrow ?_
      intro word
      change (CategoryTheory.Quotient.functor P'.relation).map (F.map word) ≫
          (CategoryTheory.Quotient.functor P'.relation).map (words y) =
        (CategoryTheory.Quotient.functor P'.relation).map (words x) ≫
          (CategoryTheory.Quotient.functor P'.relation).map (G.map word)
      rw [← (CategoryTheory.Quotient.functor P'.relation).map_comp,
        ← (CategoryTheory.Quotient.functor P'.relation).map_comp]
      exact CategoryTheory.Quotient.sound P'.relation (naturalityRelation word))

/-- Unit, triangle, pentagon and coefficient/context interchange words
specified in Definition 8.1 become equal morphisms in the syntax quotient. -/
theorem quotient_transport_coherence {P : RulePresentation R}
    {x y : FreeRuleGroupoid P.graph} (left right : x ⟶ y)
    (specified : P.relation left right) :
    (CategoryTheory.Quotient.functor P.relation).map left =
      (CategoryTheory.Quotient.functor P.relation).map right :=
  CategoryTheory.Quotient.sound P.relation specified

end SHIGURE.ConstrainedChanges
