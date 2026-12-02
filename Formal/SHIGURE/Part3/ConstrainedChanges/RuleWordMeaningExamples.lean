import Formal.SHIGURE.Part3.ConstrainedChanges.RulePseudofunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples
import Mathlib.CategoryTheory.SingleObj

/-! # Integer-labelled comparison words in Definition 8.1

The single nullary rule returns the unique object of a groupoid whose arrows have integer
degrees. The relation compares formal word degrees. Semantic evaluation, independently
specified on generators, agrees with degree on every word. The unit and composition
comparisons can therefore be tested on the actual pseudonatural evaluation of Proposition 8.2.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.Examples.IntegerWords

open CategoryTheory

/-- The integer label of an edge, in the multiplicative notation used by `SingleObj`. -/
abbrev Label := Multiplicative ℤ

/-- The chosen nonidentity unit label has additive degree one. -/
def twist : Label := Multiplicative.ofAdd 1

/-- One constant fiber suffices to test both comparison words and both unit triangles. -/
abbrev Base := Discrete Unit

/-- The sole primitive rule returns the unique object, retaining all its automorphisms. -/
abbrev rule : RuleData nullaryRuleShape where
  Data _ := SingleObj Label
  Parameter _ := Unit
  domain _ := Set.univ
  interpret _ _ := SingleObj.star Label

/-- The actual closed nullary expression witnesses the failure of the mismatched unit. -/
def candidate : RuleCandidate rule nullaryRuleShape.outputType :=
  ⟨.app PUnit.unit () (fun i => Fin.elim0 i), ⟨SingleObj.star Label,
    .app (R := rule) PUnit.unit () (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (Set.mem_univ _)⟩⟩

/-- A label supplies a generator between every pair of candidates, with its record meaning. -/
def graph : RuleComparisonGraph rule where
  Edge _ _ := Label
  meaning e := e

/-- The canonical vertex is reached by applying the actual nullary rule. -/
def vertex : FreeRuleGroupoid graph :=
  (Quiver.FreeGroupoid.of (RuleVertex graph)).obj ⟨candidate⟩

/-- A single positive generator between the specified free-groupoid vertices. -/
def edge (x y : FreeRuleGroupoid graph) (s : Label) : x ⟶ y :=
  (Quiver.FreeGroupoid.of (RuleVertex graph)).map (X := x.as) (Y := y.as) s

/-- The formal degree reads the generating labels and extends through composition and inverse. -/
private def degreeFunctor : FreeRuleGroupoid graph ⥤ SingleObj Label :=
  Quiver.FreeGroupoid.lift { obj := fun _ => SingleObj.star Label, map := fun e => e }

/-- The numerical degree of a free comparison word, before evaluating any candidate. -/
def degree {x y : FreeRuleGroupoid graph} (w : x ⟶ y) : Label := degreeFunctor.map w

/-- Degree reads a generator independently of its endpoints. -/
private theorem degree_edge (x y : FreeRuleGroupoid graph) (s : Label) :
    degree (edge x y s) = s :=
  free_lift_map_generator (V := RuleVertex graph) (D := SingleObj Label)
    { obj := fun _ => SingleObj.star Label, map := fun e => e }
    (x := x.as) (y := y.as) s

/-- Consecutive labels add, in the composition order of the one-object groupoid. -/
private theorem degree_comp {x y z : FreeRuleGroupoid graph} (v : x ⟶ y) (w : y ⟶ z) :
    degree (v ≫ w) = degree w * degree v := degreeFunctor.map_comp v w

/-- Equality transport has zero degree, even for recursively transported candidates. -/
private theorem degree_cast {x y : FreeRuleGroupoid graph} (h : x = y) :
    degree (eqToHom h) = 1 := by
  subst y
  exact degreeFunctor.map_id x

/-- A label gives an actual isomorphism, with its group inverse as inverse arrow. -/
private def labelIso {x y : SingleObj Label} (s : Label) : x ≅ y where
  hom := s
  inv := (show Label from s⁻¹)
  hom_inv_id := inv_mul_cancel s
  inv_hom_id := mul_inv_cancel s

/-- Two integer readings of free words agree if they agree on generating edges. -/
private theorem agree_on_words (F H : FreeRuleGroupoid graph ⥤ SingleObj Label)
    (agree : ∀ (x y : RuleVertex graph) (e : x ⟶ y),
      F.map (edge ⟨x⟩ ⟨y⟩ e) = H.map (edge ⟨x⟩ ⟨y⟩ e))
    {x y : FreeRuleGroupoid graph} (w : x ⟶ y) : F.map w = H.map w := by
  have natural := free_groupoid_naturality F H (fun _ => labelIso 1) (by
    intro x y e
    change (1 : Label) * (show Label from F.map (edge ⟨x⟩ ⟨y⟩ e)) =
      (show Label from H.map (edge ⟨x⟩ ⟨y⟩ e)) * (1 : Label)
    simpa only [one_mul, mul_one] using agree x y e) w
  change (1 : Label) * (show Label from F.map w) = (show Label from H.map w) * (1 : Label) at natural
  simpa only [one_mul, mul_one] using natural

/-- Evaluation of arbitrary words is computed by the formal degree, by agreement on generators. -/
theorem evaluation_eq_degree {x y : FreeRuleGroupoid graph} (w : x ⟶ y) :
    graph.freeEvaluation.map w = degree w := by
  apply agree_on_words graph.freeEvaluation degreeFunctor _ w
  intro x y e
  exact (free_lift_map_generator graph.prefunctor e).trans (degree_edge ⟨x⟩ ⟨y⟩ e).symm

/-- Presentation by equality of degrees computed from formal generator labels. -/
def presentation : RulePresentation rule where
  graph := graph
  relation _ _ f g := degree f = degree g

/-- The designated relations have equal meanings in the original groupoid. -/
theorem relations_sound : RelationsSound presentation := by
  intro x y f g h
  exact (evaluation_eq_degree f).trans (h.trans (evaluation_eq_degree g).symm)

/-- All raw data and parameters are transported by the identity. -/
private def rawMap : RuleMap rule rule where
  onData _ x := x
  onParameter _ p := p
  domain_mem _ x := x.property
  interpret_comm _ _ := rfl

/-- Every generator keeps its label between the recursively transported candidates. -/
private def generatorMap : RuleComparisonMap rawMap graph graph where
  onGenerator e := e

/-- Identity on primitive labels preserves the computed degree on arbitrary words. -/
private theorem degree_transport {x y : FreeRuleGroupoid graph} (w : x ⟶ y) :
    degree (generatorMap.freeFunctor.map w) = degree w := by
  apply agree_on_words (generatorMap.freeFunctor ⋙ degreeFunctor) degreeFunctor _ w
  intro x y e
  change degree (generatorMap.freeFunctor.map (edge ⟨x⟩ ⟨y⟩ e)) = degree (edge ⟨x⟩ ⟨y⟩ e)
  rw [show generatorMap.freeFunctor.map (edge ⟨x⟩ ⟨y⟩ e) =
      edge (generatorMap.freeFunctor.obj ⟨x⟩) (generatorMap.freeFunctor.obj ⟨y⟩) e from
    free_lift_map_generator (generatorMap.prefunctor ⋙q Quiver.FreeGroupoid.of (RuleVertex graph)) e,
    degree_edge, degree_edge]

/-- The family transport is obtained from primitive rule and edge maps, with degree descent. -/
def transport : RuleFamilyTransport (R := fun _ : Base => rule) (fun _ => presentation) where
  raw _ := rawMap
  generators _ := generatorMap
  relations _ := by
    intro x y v w h
    apply CategoryTheory.Quotient.sound presentation.relation
    exact (degree_transport v).trans (h.trans (degree_transport w).symm)

/-- Reading a transported word only uses the action on its generator labels. -/
private theorem degree_freeMap {a b : Base} (f : a ⟶ b) {x y : FreeRuleGroupoid graph}
    (w : x ⟶ y) : degree ((transport.freeMap f).map w) = degree w :=
  degree_transport w

/-- A central choice of unit label and its inverse as composition label satisfy all specified
word relations. Both coherent choices in the positive and negative examples use this constructor. -/
def words (s : Label) : RuleComparisonWords transport where
  unit _ x := edge _ x s
  comp _ _ x := edge _ _ s⁻¹
  unit_edge := by
    intro a x y e
    change degree (_ ≫ edge _ _ s) = degree (edge _ _ s ≫ _)
    simp only [degree_comp, degree_freeMap, degree_edge]
    exact mul_comm _ _
  comp_edge := by
    intro a b c f g x y e
    change degree (_ ≫ edge _ _ s⁻¹) = degree (edge _ _ s⁻¹ ≫ _)
    simp only [degree_comp, degree_freeMap, degree_edge]
    exact mul_comm _ _
  left_triangle := by
    intro a b f x
    change degree (edge _ _ s⁻¹ ≫ (transport.freeMap f).map (edge _ _ s)) = degree (eqToHom _)
    simp only [degree_comp, degree_freeMap, degree_edge, degree_cast, mul_inv_cancel]
  right_triangle := by
    intro a b f x
    change degree (edge _ _ s⁻¹ ≫ edge _ _ s) = degree (eqToHom _)
    simp only [degree_comp, degree_edge, degree_cast, mul_inv_cancel]
  pentagon := by
    intro a b c d f g k x
    change degree (edge _ _ s⁻¹ ≫ (transport.freeMap k).map (edge _ _ s⁻¹)) =
      degree (eqToHom _ ≫ edge _ _ s⁻¹ ≫ edge _ _ s⁻¹)
    simp only [degree_comp, degree_freeMap, degree_edge, degree_cast, mul_one]

/-- Equality transport of records always acts by zero, as an equality induction shows. -/
private theorem record_cast {x y : SingleObj Label} (h : x = y) : eqToHom h = (1 : Label) := by
  subst y
  rfl

/-- The identity functor has a natural automorphism for each central integer label. -/
private def recordIso (s : Label) : 𝟭 (SingleObj Label) ≅ 𝟭 (SingleObj Label) :=
  NatIso.ofComponents (fun _ => labelIso s) (by
    intro x y m
    exact mul_comm s m)

/-- The independent admissibility predicate contains all records, at every type. -/
abbrev allowed (_ : Base) : AdmissibleData rule := fun _ => Set.univ

/-- Constant record transport with a possibly nonidentity unit and inverse composition
comparison. All three coherence equations hold by arithmetic in the arrow group. -/
def records (s : Label) : RuleRecordTransport (R := fun _ : Base => rule) allowed where
  map _ := 𝟭 _
  preserves _ _ h := h
  unit _ := recordIso s
  comp _ _ := recordIso s⁻¹
  left_triangle := by
    intro a b f x
    exact mul_inv_cancel s
  right_triangle := by
    intro a b f x
    exact mul_inv_cancel s
  pentagon := by
    intro a b c d f g k x
    exact (mul_one (s⁻¹ * s⁻¹)).symm

/-- Candidate comparison components are equalities of single objects, with identity meaning. -/
private theorem candidate_comparison (s : Label) {a b : Base} (f : a ⟶ b)
    (objects : ∀ x, ((records s).map f).obj x = (transport.raw f).onData _ x)
    (x : FreeRuleGroupoid graph) :
    (transportedCandidateComparison (T := transport) (records s) f objects x).hom = (1 : Label) :=
  record_cast (((transport.raw f).eval_candidate x.as.candidate).trans (objects _).symm)

/-- The primitive meanings, unit words and composite words all agree with the same raw record
action. The verification computes each equality in the integer group. -/
def meanings (s : Label) : RuleWordMeanings (words s) (records s) where
  objects _ _ := rfl
  generators := by
    intro a b f x y e
    change (show Label from eqToHom (rawMap.eval_candidate y).symm) * (show Label from e) =
      (show Label from e) * (show Label from eqToHom (rawMap.eval_candidate x).symm)
    change (1 : Label) * (show Label from e) = (show Label from e) * 1
    rw [one_mul, mul_one]
  unit := by
    intro a x
    change graph.freeEvaluation.map (edge _ _ s) =
      s * (transportedCandidateComparison (T := transport) (records s) _ _ x).hom
    rw [evaluation_eq_degree, degree_edge, candidate_comparison, mul_one]
  comp := by
    intro a b c f g x
    change (_ * (transportedCandidateComparison (T := transport) (records s) g _ _).hom) *
        graph.freeEvaluation.map (edge _ _ s⁻¹) =
      s⁻¹ * (transportedCandidateComparison (T := transport) (records s) (f ≫ g) _ _).hom
    rw [evaluation_eq_degree, degree_edge, candidate_comparison, candidate_comparison,
      candidate_comparison]
    change (1 : Label) * 1 * s⁻¹ = s⁻¹ * 1
    rw [one_mul, one_mul, mul_one]

/-- The nullary rule preserves the independent all-record predicate on each fiber. -/
theorem local_sound (a : Base) : LocallySound rule (allowed a) := by
  intro r p x hd hx
  exact Set.mem_univ _

/-- The actual pseudonatural evaluation for the unit of additive degree one. -/
def evaluation : FamilyComparison (generatedSyntaxRuleFamily (words twist))
    (semanticRuleFamily (records twist)) :=
  evaluationPseudonatural (words twist) (records twist) (meanings twist) local_sound
    (fun _ => relations_sound)

/-- The quotient evaluation sends a generating edge at the nullary candidate to degree one. -/
theorem evaluation_generator :
    ((evaluation.app ⟨()⟩).map ((CategoryTheory.Quotient.functor presentation.relation).map
      (edge vertex vertex twist))).hom = twist :=
  (evaluation_eq_degree _).trans (degree_edge _ _ _)

/-- The evaluated syntax unitor has degree one at the actual nullary candidate. -/
theorem evaluation_unit :
    ((evaluation.app ⟨()⟩).map (((words twist).unitIso ⟨()⟩).hom.app ⟨vertex⟩)).hom = twist :=
  (evaluation_eq_degree _).trans (degree_edge _ _ _)

/-- The evaluated compositor of two identity base arrows has additive degree minus one. -/
theorem evaluation_comp :
    ((evaluation.app ⟨()⟩).map (((words twist).compIso (𝟙 (Discrete.mk ()))
      (𝟙 (Discrete.mk ()))).hom.app ⟨vertex⟩)).hom = Multiplicative.ofAdd (-1 : ℤ) :=
  (evaluation_eq_degree _).trans (degree_edge _ _ _)

/-- In the actual pseudonatural evaluation the unitor represents a nonidentity record arrow. -/
theorem evaluation_unit_ne_one :
    ((evaluation.app ⟨()⟩).map (((words twist).unitIso ⟨()⟩).hom.app ⟨vertex⟩)).hom ≠
      (1 : Label) := by
  rw [evaluation_unit]
  exact (by decide : (1 : ℤ) ≠ 0)

/-- Keeping the same primitive transport, generators and twisted record action while choosing
the internally coherent zero-degree words would identify zero and one at the nullary candidate. -/
theorem untwisted_words_no_twisted_meanings :
    ¬ Nonempty (RuleWordMeanings (words 1) (records twist)) := by
  rintro ⟨wrong⟩
  have h := wrong.unit (Discrete.mk ()) vertex
  change graph.freeEvaluation.map (edge _ _ 1) =
    twist * (transportedCandidateComparison (T := transport) (records twist) _ _ vertex).hom at h
  rw [evaluation_eq_degree, degree_edge, candidate_comparison, mul_one] at h
  exact (by decide : (1 : Label) ≠ twist) h

end SHIGURE.ConstrainedChanges.Examples.IntegerWords
