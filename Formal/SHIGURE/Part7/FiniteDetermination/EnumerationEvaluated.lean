import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAdmission
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAlgorithm
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRealization
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # Recovering the evaluated conditional groupoid of Theorem 23.2

This construction uses the ambient model category of Chapter 7. A
fixed endpoint here means a chosen identification with the given model.
When a problem also prescribes the identity on certain observation or
parameter sorts, this is a separate condition on the action in each
direction, including the two maps of that identification. The ambient
test for a permitted theory label alone does not impose this condition.

## Implementation notes

Use the actual two successive categorical pullbacks of Construction 8.8.
The value function receives the original admissible record and its semantic
identification. The executable procedure tests membership on the finite tables.
Requiring a decision procedure on the entire set of values would impose extra
computability away from the finite input. Applying evaluation to the unfixed
step would exclude requirements depending on its identification.

The image is the full subgroupoid cut out by the permitted interpretations
of the fixed identification. We retain the type names of record comparisons
even if two names have the same interpretation. Thus the computation needs
no faithfulness of the input catalogues.
-/

universe u v w r s b c e

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory CategoryTheory.Limits Observation Labeling ConstrainedChanges SemanticChanges

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {S : Steps L P}
variable {B : Type b} [Groupoid.{c} B] {H : S.Admission B}

/-- Match the finite choice of endpoint with Construction 8.8. -/
def Side.endpoint : Side → EndpointChoice
  | .source => .source
  | .target => .target

/-- The catalogue projection of the chosen endpoint is exactly its
semantic projection after realization of the step. -/
theorem Steps.endpoint_eq (S : Steps L P) (side : Side) :
    S.atSide side ⋙ Node.native L = S.native ⋙ side.endpoint.functor TotalModel := by
  cases side <;> rfl

/-- Execute a given primitive procedure on the indicated finite entries. -/
private def onEntries {X Y : Type*} (p : Procedure X) (f : Y → X) : Procedure Y :=
  ⟨p.condition ∘ f,p.test ∘ f,fun a => p.correct (f a)⟩

namespace Steps.Admission.Laws

variable (h : H.Laws) (D : S.Solution ⥤ L.Node) (a : L.Node)

/-- The first pullback of Construction 8.8, with all independent admissible
records and actual identifications in the total model category. -/
abbrev Endpoint := EndpointFiber ((h.steps ⋙ D) ⋙ Node.native L) (Core.mk a.obj)

/-- The prescribed range of actual endpoint identifications. Only their
interpretation needs a catalogue label, since all state bijections are searched. -/
def named : ObjectProperty (h.Endpoint D a) := fun z =>
  ∃ g : (D.obj (h.step z.fst)).index ⟶ a.index,
    z.iso.hom.iso.hom.base = (L.theoryIso g).hom

/-- The first pullback has a finite table representative exactly when its
fixed identification belongs to the specified type range. -/
theorem named_iff (z : h.Endpoint D a) :
    h.named D a z ↔ ∃ q : Conditional (h.steps ⋙ D) a, q.obj = z :=
  (Conditional.image_iff z).symm

/-- At both algorithm entry points the displayed functor is the actual
source or target of the change read out of the admissible record. -/
theorem endpoint_eq (side : Side) :
    (h.steps ⋙ S.atSide side) ⋙ Node.native L =
      h.native ⋙ side.endpoint.functor TotalModel := by
  cases side <;> rfl

/-- The original record with the chosen identification in the permitted
type range. Its comparison equation is interpreted on total isomorphisms. -/
def marked (x : Conditional D a × B) (hx : H.extra.condition (x.1.step.raw,x.2)) :
    Conditional (h.steps ⋙ D) a :=
  ⟨h.ofStep x.1.step x.2 hx,x.1.ident⟩

variable (test : Procedure (Conditional D a × B))

/-- Construct the final executable filters from the raw groupoid laws.
No identities or closure conditions are requested on a filtered list. -/
def restrictions : Restrictions (Conditional D a) B where
  objects := ⟨onEntries H.extra (fun x => (x.1.step.raw,x.2)),test⟩
  compare x y :=
    let m := H.compare (x.1.step.raw,x.2) (y.1.step.raw,y.2)
    let f := fun p : (x.1 ⟶ y.1) × (x.2 ⟶ y.2) => Move.read p.1.val p.2
    ⟨onEntries m.comparison f,onEntries m.parameter f,onEntries m.witness f⟩
  refl {x} _ := by
    change (H.compare _ _).valid (Move.read (𝟙 x.1.step) (𝟙 x.2))
    rw [Move.read_id]
    exact (h.refl _).2
  trans {x y z} _ _ _ f g hf hg := by
    change (H.compare _ _).valid (Move.read (f.1.val ≫ g.1.val) (f.2 ≫ g.2))
    rw [Move.read_comp]
    exact (h.trans _ _ ⟨Move.read_structural _ _,hf⟩ ⟨Move.read_structural _ _,hg⟩).2
  symm {x y} _ _ f hf := by
    change (H.compare _ _).valid (Move.read (Groupoid.inv f.1.val) (Groupoid.inv f.2))
    rw [Move.read_inv]
    exact (h.symm _ ⟨Move.read_structural _ _,hf⟩).2

/-- At a given pair all three procedures act on the actual type, both
complete state bijections and the specified witness correspondence. -/
theorem compare_iff (x y : Conditional D a × B) (f : x.1 ⟶ y.1) (i : x.2 ⟶ y.2) :
    ((h.restrictions D a test).compare x y).valid (f,i) ↔
      (H.compare (x.1.step.raw,x.2) (y.1.step.raw,y.2)).valid (Move.read f.val i) := Iff.rfl

/-- The first pullback object associated with every surviving table,
before its permitted value is reinserted. -/
def mark (x : (h.restrictions D a test).Record) : Conditional (h.steps ⋙ D) a :=
  h.marked D a x.data x.valid.1

variable (x y : (h.restrictions D a test).Record)

/-- The admissible record comparison is constructed from a checked fixed
square together with its full witness correspondence. -/
private def recordHom (f : x ⟶ y) :
    (h.mark D a test x).step ⟶ (h.mark D a test y).step :=
  h.comparison (x := (h.mark D a test x).step) (y := (h.mark D a test y).step)
    f.val.1.val f.val.2 f.property

/-- The original square is recovered exactly on the two lawful steps. -/
private theorem record_hom_map (f : x ⟶ y) :
    h.steps.map (h.recordHom D a test x y f) = f.val.1.val :=
  h.map_comparison (x := (h.mark D a test x).step) (y := (h.mark D a test y).step)
    f.val.1.val f.val.2 f.property

/-- The full Hom of the original admissible records with fixed identification.
The reverse direction reads the primitive fields of the given raw comparison. -/
noncomputable def markedHom :
    (x ⟶ y) ≃ (h.mark D a test x ⟶ h.mark D a test y) where
  toFun f := ⟨h.recordHom D a test x y f,by
    change x.data.1.fixed y.data.1 (h.steps.map (h.recordHom D a test x y f))
    rw [h.record_hom_map]
    exact f.val.1.property⟩
  invFun g := ⟨(⟨h.steps.map g.val,g.property⟩,g.val.hom.val.aux),by
    change (H.compare _ _).valid (Move.read (h.steps.map g.val) g.val.hom.val.aux)
    rw [h.read_map]
    exact g.val.hom.property.2⟩
  left_inv f := Subtype.ext (Prod.ext (Subtype.ext (h.record_hom_map D a test x y f)) rfl)
  right_inv g := Subtype.ext (ObjectProperty.hom_ext _ (Subtype.ext (h.read_map g.val)))

/-- Realize each surviving table in the first categorical pullback, with
both groupoid operations computed from the raw component operations. -/
noncomputable def fixed : (h.restrictions D a test).Record ⥤ h.Endpoint D a :=
  let F : (h.restrictions D a test).Record ⥤ Conditional (h.steps ⋙ D) a :=
    { obj := h.mark D a test
      map := fun {x y} f => h.markedHom D a test x y f
      map_id := fun x => Subtype.ext (ObjectProperty.hom_ext _ (Subtype.ext
        (Move.read_id x.data.1.step x.data.2)))
      map_comp := fun f g => Subtype.ext (ObjectProperty.hom_ext _ (Subtype.ext
        (Move.read_comp f.val.1.val g.val.1.val f.val.2 g.val.2))) }
  F ⋙ Conditional.native _ _

/-- All comparisons of the actual first pullback, including nontrivial
witness automorphisms invisible in the underlying total model square. -/
noncomputable def fixedHom :
    (x ⟶ y) ≃ ((h.fixed D a test).obj x ⟶ (h.fixed D a test).obj y) :=
  (h.markedHom D a test x y).trans (Conditional.homEquiv (h.mark D a test x) (h.mark D a test y))

/-- The equivalence of Hom sets uses exactly the realization functor. -/
theorem fixed_hom_apply (f : x ⟶ y) :
    h.fixedHom D a test x y f = (h.fixed D a test).map f := rfl

/-- Realization of the fixed comparison retains the original Chapter 7
square, computed on the same step and the same two endpoint isomorphisms. -/
theorem fixed_map_native (f : x ⟶ y) :
    h.native.map ((h.fixed D a test).map f).fst = S.native.map f.val.1.val :=
  congrArg S.native.map (h.record_hom_map D a test x y f)

/-- Evaluation data at the specified coefficient in Construction 8.8.
The procedure can test membership directly on the tables, even if the
ambient set of values is infinite. -/
structure Evaluation (E : Type e) where
  /-- Value on the original record and its actual fixed isomorphism. -/
  value : h.Endpoint D a → E
  /-- The allowed subset of values in (8.1). -/
  values : Set E
  /-- A terminating test on candidate entries, including the fixed data. -/
  procedure : Procedure (Conditional D a × B)

namespace Evaluation

variable {h D a} {E : Type e} (T : h.Evaluation D a E)

/-- The original invariance in Construction 8.8 and correctness of the
specified finite test in Theorem 23.2. Only records satisfying the first
three structural tests and the extra test need a semantic evaluation. -/
structure Sound : Prop where
  /-- The original value is constant on each actual fixed comparison. -/
  invariant : ∀ {x y}, (x ⟶ y) → T.value x = T.value y
  /-- The procedure decides the indicated subset on independently qualified data. -/
  correct : ∀ x (hx : H.extra.condition (x.1.step.raw,x.2)),
    T.procedure.condition x ↔ T.value (h.marked D a x hx).obj ∈ T.values

/-- The executable output type for the two sets of primitive procedures. -/
abbrev Output := (h.restrictions D a T.procedure).Record

/-- No proof of semantic correctness is inspected during the finite traversal. -/
def run (side : Side) (a : L.Node) (T : h.Evaluation (S.atSide side) a E)
    (J : Catalogue I) (C : Catalogue P) (t : TheoryEquality L) (witnesses : Batch B) :
    Run T.Output :=
  conditional S side a J C t witnesses (h.restrictions _ _ T.procedure)

namespace Sound

variable {T} (j : T.Sound)

/-- Invariance on the actual endpoint comparisons gives exactly the
discrete-valued functor of Construction 8.8. -/
def evaluator : h.Endpoint D a ⥤ Discrete E where
  obj x := ⟨T.value x⟩
  map f := eqToHom (Discrete.ext (j.invariant f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Equation (8.1) with the original admissible record groupoid and the
identification-dependent value. The value witness is retained as data. -/
abbrev Solutions :=
  ConditionalFiber ((h.steps ⋙ D) ⋙ Node.native L) (Core.mk a.obj) j.evaluator T.values

/-- Soundness of the computation into the second pullback. The first
projection keeps the original identification in the total category. -/
noncomputable def realization : T.Output ⥤ j.Solutions :=
  (Good j.evaluator T.values).lift (h.fixed D a T.procedure)
    (fun x => (j.correct x.data x.valid.1).mp x.valid.2) ⋙
    includeGoodEvaluation j.evaluator T.values

/-- The value paired with the recovered record is its actual evaluation. -/
theorem realization_value (x : T.Output) :
    (j.realization.obj x).snd.as.val = T.value (h.mark D a T.procedure x).obj := rfl

/-- The complete comparison set in the actual evaluated two-fiber.
The unique comparison of the displayed values comes from Part III. -/
noncomputable def allHom (x y : T.Output) :
    (x ⟶ y) ≃ (j.realization.obj x ⟶ j.realization.obj y) :=
  (h.fixedHom D a T.procedure x y).trans
    (evaluatedHomEquiv j.evaluator T.values (j.realization.obj x) (j.realization.obj y))

/-- The computed Hom bijection is functorial on exactly the recovered
records, without choosing isomorphic representatives of their witnesses. -/
theorem all_hom_apply {x y : T.Output} (f : x ⟶ y) :
    j.allHom x y f = j.realization.map f := rfl

/-- The projection to the underlying actual square agrees with the
finite comparison of the original two steps. -/
theorem native_square {x y : T.Output} (f : x ⟶ y) :
    h.native.map (j.realization.map f).fst.fst = S.native.map f.val.1.val :=
  h.fixed_map_native D a T.procedure x y f

/-- The permitted name of the fixed comparison is required only at the
object level. Every arrow of the original evaluated groupoid between
two such objects must be recovered. -/
abbrev permitted : ObjectProperty j.Solutions := fun z => h.named D a z.fst

/-- The subset witness and its discrete comparison are uniquely determined
by the original record and fixed identification. -/
private theorem solution_ext {x y : j.Solutions} (e : x.fst = y.fst) : x = y := by
  have t := conditionalFiber_value_unique _ _ j.evaluator T.values x y e
  rcases x with ⟨x,⟨a⟩,i⟩
  rcases y with ⟨y,⟨b⟩,k⟩
  change x = y at e
  change a = b at t
  subst y b
  have hik : i = k := Iso.ext (Subsingleton.elim _ _)
  subst k
  rfl

/-- Theorem 23.2, exact object image. Reconstruct the finite identification
from the specified theory label and actual isomorphism, then use (8.1)
to prove that the independent table test accepts this precise record. -/
theorem image_iff (z : j.Solutions) :
    (∃ x : T.Output, j.realization.obj x = z) ↔ j.permitted z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.data.1.ident.1, Node.realize_base x.data.1.ident⟩
  · intro hz
    obtain ⟨q,hq⟩ := (h.named_iff D a z.fst).mp hz
    let p : Conditional D a × B := (⟨h.step q.step,q.ident⟩,q.step.obj.data.2)
    have hp : H.extra.condition (p.1.step.raw,p.2) := q.step.property.2
    have ht : T.procedure.condition p := by
      apply (j.correct p hp).mpr
      change T.value q.obj ∈ T.values
      rw [hq]
      exact (forgetEvaluationWitness j.evaluator T.values |>.obj z).property
    exact ⟨⟨p,hp,ht⟩,j.solution_ext hq⟩

/-- Realization into the specified range of fixed theory comparisons.
The target retains all comparisons of the original conditional groupoid. -/
noncomputable def reading : T.Output ⥤ j.permitted.FullSubcategory :=
  j.permitted.lift j.realization (fun x => (j.image_iff _).mp ⟨x,rfl⟩)

/-- Theorem 23.2 recovers the entire evaluated groupoid. The resulting
equivalence is valid even with multiple labels for a fixed interpretation. -/
theorem reading_is_equivalence : j.reading.IsEquivalence where
  faithful := ⟨fun {x y} {_ _} e =>
    (j.allHom x y).injective (congrArg (fun f => f.hom) e)⟩
  full := ⟨fun {x y} f => ⟨(j.allHom x y).symm f.hom,
    ObjectProperty.hom_ext _ ((j.allHom x y).apply_symm_apply f.hom)⟩⟩
  essSurj := ⟨fun z => by
    obtain ⟨x,hx⟩ := (j.image_iff z.obj).mpr z.property
    exact ⟨x,⟨ObjectProperty.isoMk _ (eqToIso hx)⟩⟩⟩

/-- Explicit comparison between the finite tables and the original solutions
at the chosen coefficient in Construction 8.8. -/
noncomputable def equivalence : T.Output ≌ j.permitted.FullSubcategory :=
  letI := j.reading_is_equivalence
  j.reading.asEquivalence

end Sound

namespace Sound

variable {side : Side} {T : h.Evaluation (S.atSide side) a E} (j : T.Sound)
variable (J : Catalogue I) (C : Catalogue P) (t : TheoryEquality L) (witnesses : Batch B)

/-- In either endpoint problem, the computed square is the underlying
square in the original fixed change groupoid of Construction 8.8. -/
theorem actual_square {x y : T.Output} (f : x ⟶ y) :
    h.native.map (j.realization.map f).fst.fst =
      (Conditional.actualSquares (S := S) (D := S.atSide side)
        (side.endpoint.functor _) (S.endpoint_eq side) x.data.1 y.data.1 f.val.1).2.val.fst :=
  j.native_square f

/-- The returned list contains precisely the original evaluated objects
whose fixed interpretation occurs in the type catalogue. -/
theorem run_image_iff (z : j.Solutions) :
    (∃ x ∈ (run side a T J C t witnesses).output.objects.values, j.realization.obj x = z) ↔
      j.permitted z := by
  rw [← j.image_iff]
  exact ⟨fun ⟨x,_,hx⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ =>
    ⟨x,(run side a T J C t witnesses).output.objects.complete x,hx⟩⟩

/-- Every comparison in (8.1) is recovered at the indicated original
records, including all possible correspondences of their witnesses. -/
theorem run_hom (x y : T.Output) (f : j.realization.obj x ⟶ j.realization.obj y) :
    ∃ g ∈ ((run side a T J C t witnesses).output.arrows x y).values, j.realization.map g = f :=
  ⟨(j.allHom x y).symm f, ((run side a T J C t witnesses).output.arrows x y).complete _,
    (j.allHom x y).apply_symm_apply f⟩

/-- The finite composition table realizes each prescribed composite in
the full evaluated conditional groupoid. -/
theorem run_composite (x y z : T.Output) (f : j.realization.obj x ⟶ j.realization.obj y)
    (g : j.realization.obj y ⟶ j.realization.obj z) :
    ∃ p : x ⟶ y, ∃ q : y ⟶ z,
      ⟨x,y,z,p,q,p ≫ q⟩ ∈ (run side a T J C t witnesses).output.compositions ∧
      j.realization.map p = f ∧ j.realization.map q = g ∧ j.realization.map (p ≫ q) = f ≫ g := by
  obtain ⟨p,_,hp⟩ := j.run_hom J C t witnesses x y f
  obtain ⟨q,_,hq⟩ := j.run_hom J C t witnesses y z g
  exact ⟨p,q,(run side a T J C t witnesses).output.complete p q,hp,hq,
    (j.realization.map_comp p q).trans (congrArg₂ (fun m n => m ≫ n) hp hq)⟩

/-- The decision concerns actual evaluated solutions at the chosen endpoint. -/
theorem run_positive :
    (run side a T J C t witnesses).solve.positive = true ↔
      Nonempty j.permitted.FullSubcategory := by
  rw [Run.solve_iff]
  exact ⟨Nonempty.map j.reading.obj,Nonempty.map j.equivalence.inverse.obj⟩

/-- Theorem 23.2, failure case. Replaying every preceding structural and
final table test excludes exactly the actual evaluated solutions in range. -/
theorem run_replay (log : List Block × Block) :
    let r := run side a T J C t witnesses
    r.replay log = true ↔ log = r.certificate ∧ IsEmpty j.permitted.FullSubcategory := by
  dsimp only
  rw [Run.replay_iff]
  exact and_congr_right fun _ =>
    ⟨fun hx => ⟨fun z => hx.false (j.equivalence.inverse.obj z)⟩,
     fun hz => ⟨fun x => hz.false (j.reading.obj x)⟩⟩

end Sound
end Evaluation
end Steps.Admission.Laws

end SHIGURE.FiniteDetermination.Search
