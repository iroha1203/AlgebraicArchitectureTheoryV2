import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Rules

/-! # Relative reconstruction from Chapter 8 admissibility data

Start with the actual rule transport of Construction 20.5. The reading
of the raw output category and the label equivalences of the primitive
types precede the predicate Q. The admissible, marked and evaluated
comparisons are then derived successively. An extra fixed part is treated
by a separate two-fiber product before the endpoint is marked.

## Implementation notes

Construct the comparison from the raw Chapter 8 rule family and the primitive label
equivalences. This permits the same argument after a separate fixed pullback.
Requiring a comparison on the already evaluated solution fibers would assume part of
Theorem 22.5.
-/

noncomputable section

universe b h v u w m k r s t z l n i j p q

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

namespace RuleFamily

variable {U : Type b} [Category.{h} U]
  {S : RuleShape.{r}} {H : U → RuleData.{r,u} S}
  [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  {Q : ∀ a, AdmissibleData (H a)} (T : RuleRecordTransport Q)
  {M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}}
  (B : FamilyComparison (semanticRuleFamily T) M)
  (point : FamilyComparison (terminalGroupoidFamily (B := U)) M)
  (d : ∀ a, Labels (H a)) [∀ a, Groupoid.{z} ((d a).Data S.outputType)]
  (F : ∀ a, (H a).Data S.outputType ⥤ (d a).Data S.outputType)
  (names : ∀ a x, (F a).obj x = (d a).data S.outputType x)
  [∀ a, (F a).Full] [∀ a, (F a).Faithful]
  (models : ∀ a : U, Row.{m,w,n,l} (M.obj ⟨a⟩))

/-- The chosen reading of each output category transports its groupoid structure to the input
of the rule predicate. -/
local instance (a : U) : Groupoid.{z} (((d a).view (Q a)).rules.Data S.outputType) :=
  inferInstanceAs (Groupoid.{z} ((d a).Data S.outputType))

/-- No equivalence on admissible records is an input to this construction.
It follows from the raw comparisons and independent predicate tables. -/
def presentation : Presentation (fromCoefficientRule T B point) :=
  Row.presentation (R := fromCoefficientRule T B point)
    (fun a => Row.rules (Q a) (d a) (F a) (names a)) models

variable (A : Evaluation.{b,h,v,u,w,m,k} (fromCoefficientRule T B point))

/-- Formula (22.4) from primitive admissibility data for the moving rule. -/
def solutions (N : Row.{b,h,i,j} U) :
    A.Total ≌ (presentation T B point d F names models).Local A N.reading :=
  (presentation T B point d F names models).equivalence A N.reading

/-- Reading every component of a solution records the actual raw output,
also when that output was not supplied by a generating rule tree. -/
theorem data (x : A.Total) :
    (((presentation T B point d F names models).total A).obj x).fiber.fst.fst.obj =
      (d x.base).data S.outputType x.fiber.fst.fst.obj :=
  names x.base _

/-- The transported record retains its original action T, its independently
checked admissibility and the original evaluation action. -/
theorem transported (x : A.Total) {a : U} (τ : x.base ⟶ a) :
    let y := ((presentation T B point d F names models).total A).obj (push x τ)
    y.fiber.fst.fst.obj = (d a).data S.outputType ((T.map τ).obj x.fiber.fst.fst.obj) ∧
      y.fiber.fst.fst.obj ∈ ((d a).view (Q a)).predicates S.outputType ∧
      y.fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val :=
  ⟨names a _,((d a).admitted (Q a) (F a) (names a) _).mp
    (T.preserves τ _ x.fiber.fst.fst.property),rfl⟩

/-- All comparisons inside the conditional fiber use the given primitive
components, prior to the two independent fixed and value conditions. -/
theorem comparison {a : U} {x y : A.family.obj ⟨a⟩} (f : x ⟶ y) :
    ((presentation T B point d F names models).homEquiv A a x y f).fst.fst.hom =
      (F a).map f.fst.fst.hom := rfl

end RuleFamily

namespace Row

variable {X : Type u} [Category.{v} X] {Y : Type m} [Category.{w} Y]
  {Z : Type t} [Category.{s} Z] (D : Row X) (E : Row Y) (N : Row Z)
  (F : X ⥤ Z) (G : Y ⥤ Z)

/-- Read the two legs of a fixed-part condition on independent table
categories. The chosen identification is part of the resulting record. -/
def pullback : Row (CategoricalPullback F G) :=
  let l := D.reading.funInvIdAssoc (F ⋙ N.reading.functor)
  let r := E.reading.funInvIdAssoc (G ⋙ N.reading.functor)
  let K := pullbackMap (F := F) (G := G)
    (F' := D.reading.inverse ⋙ F ⋙ N.reading.functor)
    (G' := E.reading.inverse ⋙ G ⋙ N.reading.functor)
    D.reading.functor N.reading.functor E.reading.functor l r
  letI : K.IsEquivalence :=
    Pullback.isEquivalence (F := F) (G := G)
      (F' := D.reading.inverse ⋙ F ⋙ N.reading.functor)
      (G' := E.reading.inverse ⋙ G ⋙ N.reading.functor)
      D.reading.functor N.reading.functor E.reading.functor l r
  ofEquivalence K.asEquivalence

/-- The additional two-fiber product preserves the first comparison of the underlying
records. -/
theorem pullback_map {x y : CategoricalPullback F G} (f : x ⟶ y) :
    ((D.pullback E N F G).reading.functor.map f).fst = D.reading.functor.map f.fst ∧
    ((D.pullback E N F G).reading.functor.map f).snd = E.reading.functor.map f.snd :=
  ⟨rfl,rfl⟩

end Row

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  {K : Pseudofunctor (LocallyDiscrete U) Cat.{s,t}}
  (restrict : FamilyComparison R.changes K)
  (diagram : FamilyComparison (terminalGroupoidFamily (B := U)) K)
  (N : ∀ a : U, Row.{t,s,p,q} (K.obj ⟨a⟩))

/-- A further fixed portion of each record in Construction 20.5. Its
comparison is derived from the actual restriction and selected diagram. -/
def withFixed : Presentation (R.withFixed restrict diagram) :=
  Row.presentation (R := R.withFixed restrict diagram)
    (fun a => (Row.ofEquivalence (P.record a)).pullback
      (Row.ofEquivalence (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1})))
      (N a) (restrict.app a) (diagram.app a))
    (fun a => Row.ofEquivalence (P.model a))

/-- The record comparison on the further fixed part still uses the original
raw comparison. The given fixed square imposes the rest of the condition. -/
theorem withFixed_map {a : U}
    {x y : (R.withFixed restrict diagram).changes.obj ⟨a⟩} (f : x ⟶ y) :
    (((P.withFixed restrict diagram N).record a).functor.map f).fst =
      (P.record a).functor.map f.fst := rfl

end Presentation

end SHIGURE.Reconstruction.Relative
