import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Fixed
import Formal.SHIGURE.Part3.ConstrainedChanges.RulePseudofunctor

/-! # Primitive admissible rules and the retained fixed part

## Implementation notes

Construction 20.5 uses the independent admissible groupoid of Definition 8.1.
A rule's comparison data can include a fixed-part identification and witnesses.
We also exhibit its formation from a restriction functor and a fixed diagram by
Construction 8.8's first pullback. This retains the chosen identifications and
their compatibility on every arrow. Restricting objects by equality of fixed data
would discard these choices. The rule syntax is used only where a primitive
expression is actually supplied, without assuming that it generates all records.
-/

universe b h v u w m k r s t

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory SHIGURE.ConstrainedChanges

variable {U : Type b} [Category.{h} U]

namespace Records

variable (R : Records.{b,h,v,u,w,m} U)
  {K : Pseudofunctor (LocallyDiscrete U) Cat.{s,t}}
  (restrict : FamilyComparison R.changes K)
  (diagram : FamilyComparison (terminalGroupoidFamily (B := U)) K)

/-- Construction 20.5, retaining an explicit identification on the fixed part.
Here K can be the family of diagrams on the fixed declarations and `restrict`
the restriction of a record to them. The endpoint is still read on the record. -/
def withFixed : Records U where
  changes := endpointChangeFamily R.changes K restrict diagram
  groupoid a := by
    letI : ∀ i : U, IsGroupoid ((terminalGroupoidFamily (B := U)).obj ⟨i⟩) :=
      fun _ => inferInstanceAs (IsGroupoid (Discrete PUnit.{1}))
    exact twoPullbackFiber_isGroupoid _ _ _ restrict diagram a
  models := R.models
  endpoint := (twoPullbackFirstProjection _ _ _ restrict diagram).comp R.endpoint
  input := R.input
  mark := R.mark
  unit := R.unit
  comp := R.comp

variable (A : Evaluation.{b,h,v,max u s,w,m,k} (R.withFixed restrict diagram))

/-- Construction 20.5, transport of the chosen identification of the fixed
data uses both specified comparison isomorphisms, also for coefficient arrows. -/
theorem push_fixed (x : A.Total) {j : U} (τ : x.base ⟶ j) :
    (push x τ).fiber.fst.fst.iso =
      (restrict.naturality τ).app x.fiber.fst.fst.fst ≪≫
        (K.map τ.toLoc).toFunctor.mapIso x.fiber.fst.fst.iso ≪≫
          ((diagram.naturality τ).app x.fiber.fst.fst.snd).symm := rfl

/-- Every comparison in Construction 20.5 respects the fixed part,
including the specified comparison of its two identifications. -/
theorem comparison_fixed {x y : A.Total} (f : x ⟶ y) :
    (restrict.app y.base).map f.fiber.fst.fst.fst ≫ y.fiber.fst.fst.iso.hom =
      (push x f.base).fiber.fst.fst.iso.hom ≫
        (diagram.app y.base).map f.fiber.fst.fst.snd :=
  f.fiber.fst.fst.w

end Records

section CoefficientRules

variable {S : RuleShape.{r}} {H : U → RuleData.{r,u} S}
  [∀ i : U, Groupoid.{v} ((H i).Data S.outputType)]
  {Q : ∀ i, AdmissibleData (H i)} (T : RuleRecordTransport Q)
  {M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}}
  (P : FamilyComparison (semanticRuleFamily T) M)
  (a : FamilyComparison (terminalGroupoidFamily (B := U)) M)

/-- Construction 20.5 over the joint base of coefficients and inputs.
Use the Chapter 8 admissible-record action and its selected realization
directly. The unit and composition laws on the selected object follow
by evaluating the given comparison at the unique terminal object. -/
def fromCoefficientRule : Records U where
  changes := semanticRuleFamily T
  groupoid i := inferInstanceAs (IsGroupoid (AdmissibleGroupoid (H i) (Q i)))
  models := M
  endpoint := P
  input i := (a.app i).obj ⟨PUnit.unit⟩
  mark τ := (a.naturality τ).app ⟨PUnit.unit⟩
  unit i := by
    refine (a.unit i ⟨PUnit.unit⟩).trans ?_
    refine Eq.trans (congrArg (a.app i).map ?_) ((a.app i).map_id ⟨PUnit.unit⟩)
    apply Discrete.instSubsingletonDiscreteHom _ _ |>.elim
  comp {i j k} τ σ := by
    refine (a.composition τ σ ⟨PUnit.unit⟩).trans ?_
    have h : (Cat.Hom.toNatIso
        ((terminalGroupoidFamily (B := U)).mapComp τ.toLoc σ.toLoc)).hom.app ⟨PUnit.unit⟩ =
        𝟙 (Discrete.mk PUnit.unit) := Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _
    rw [h]
    exact (congrArg (fun r => r ≫ _) ((a.app k).map_id ⟨PUnit.unit⟩)).trans (Category.id_comp _)

/-- Every solution of the original coefficient-dependent rule carries the
primitive record along the specified arrow. In particular the target witnesses
satisfy Chapter 8's admissibility condition without an inverse coefficient map. -/
theorem push_coefficient_rule
    (A : Evaluation (fromCoefficientRule T P a)) (x : A.Total) {j : U} (τ : x.base ⟶ j) :
    (push x τ).fiber.fst.fst.obj = (T.map τ).obj x.fiber.fst.fst.obj ∧
      (T.map τ).obj x.fiber.fst.fst.obj ∈ Q j S.outputType ∧
      (push x τ).fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val :=
  ⟨rfl, T.preserves τ _ x.fiber.fst.fst.property, rfl⟩

end CoefficientRules

section Primitive

variable {S : RuleShape.{r}} {H : U → RuleData.{r,u} S}
  [∀ i : U, Groupoid.{v} ((H i).Data S.outputType)]
  {Q : ∀ i, AdmissibleData (H i)} (T : RuleRecordTransport Q)
  {M : Type m} [Category.{w} M] [IsGroupoid U]
  (P : FamilyComparison (semanticRuleFamily T) (constant U M)) (a : U ⥤ M)

/-- Construction 20.5, obtain moving records from Definition 8.1's transport
of raw records and preservation of admissibility. The specified endpoint β
is compared on the full admissible groupoids. -/
def fromRule : Records U :=
  letI : ∀ i : U, IsGroupoid ((semanticRuleFamily T).obj ⟨i⟩) := fun i =>
    inferInstanceAs (IsGroupoid (AdmissibleGroupoid (H i) (Q i)))
  moving (semanticRuleFamily T) P a

variable (A : Evaluation.{b,h,v,u,w,m,k} (fromRule T P a))

/-- The record in a transported solution is admissible by the preservation
law on primitive records, with all its original witnesses transported. -/
theorem push_admissible (x : A.Total) {j : U} (τ : x.base ⟶ j) :
    (push x τ).fiber.fst.fst.obj = (T.map τ).obj x.fiber.fst.fst.obj ∧
      (T.map τ).obj x.fiber.fst.fst.obj ∈ Q j S.outputType :=
  ⟨rfl, T.preserves τ _ x.fiber.fst.fst.property⟩

/-- If the record in a solution is given by a typed expression, its
transport agrees with the primitive action on parameters and all subterms.
Only the raw-record square of Definition 8.1 is used here. -/
theorem push_eval_candidate (x : A.Total) {j : U} (τ : x.base ⟶ j)
    (raw : RuleMap (H x.base) (H j))
    (objects : ∀ c, (T.map τ).obj c = raw.onData S.outputType c)
    (e : RuleCandidate (H x.base) S.outputType) (he : x.fiber.fst.fst.obj = e.eval) :
    (push x τ).fiber.fst.fst.obj = (raw.candidate e).eval := by
  rw [(push_admissible T P a A x τ).1, objects, he, raw.eval_candidate]

/-- The compositors acting on comparisons of solutions are the original
record comparators, including their action on witnesses in Chapter 8. -/
theorem comp_rule {x y z : A.Total} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).fiber.fst.fst.hom =
      (T.comp f.base g.base).hom.app x.fiber.fst.fst.obj ≫
        (T.map g.base).map f.fiber.fst.fst.hom ≫ g.fiber.fst.fst.hom := rfl

end Primitive

section FixedRule

variable {S : RuleShape.{r}} {H : RuleData.{r,u} S}
  [Groupoid.{v} (H.Data S.outputType)] {Q : AdmissibleData H}
  {M : Type m} [Category.{w} M] [IsGroupoid U]
  {K : Type s} [Category.{t} K] {D : Type*} [Category D]
  (restriction : AdmissibleGroupoid H Q ⥤ K ⥤ D) (diagram : K ⥤ D)
  (P : AdmissibleGroupoid H Q ⥤ M) (a : U ⥤ M)

/-- Construction 20.5 with a fixed rule H and a prescribed diagram on the
fixed declarations K. The restriction mark becomes part of each independent
record, before imposing the endpoint mark and the evaluation condition. -/
def fixedRule : Records U :=
  fixed ((Limits.CategoricalPullback.π₁ restriction
    ((Functor.const (Discrete PUnit.{1})).obj diagram)) ⋙ P) a

/-- For the original admissible rule, each coordinate of the fixed diagram
has the required commuting square under *every* solution comparison. -/
theorem fixedRule_comparison
    (A : Evaluation (fixedRule restriction diagram P a)) {x y : A.Total} (f : x ⟶ y)
    (i : K) :
    (restriction.map f.fiber.fst.fst.fst).app i ≫ y.fiber.fst.fst.iso.hom.app i =
      x.fiber.fst.fst.iso.hom.app i := by
  have w := endpointFiber_hom_condition restriction diagram
    (x := x.fiber.fst.fst) (y := y.fiber.fst.fst) f.fiber.fst.fst
  exact NatTrans.congr_app w i

end FixedRule

end SHIGURE.SolutionFamily
