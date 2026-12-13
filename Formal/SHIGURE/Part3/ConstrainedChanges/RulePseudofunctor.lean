import Formal.SHIGURE.Part3.ConstrainedChanges.RuleTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Functor.Cat

/-! # The pseudofunctor and pseudonatural evaluation of admissible rules

Definition 8.1 and Proposition 8.2, including the specified unit/composite
comparison words and their triangle, pentagon and interchange relations.

## Implementation notes

`RuleTransport` constructs every individual syntax transport from its
generator map. Here the specified comparison words are evaluated in the
quotient and assembled with the native mathlib pseudofunctor constructor.
The three coherence assumptions below are precisely the triangle and
pentagon equations imposed in Definition 8.1. Evaluation compatibility
with those comparison words is separately stated at each candidate; it is
not a completeness or full-faithfulness assumption.
-/

universe u v w z h

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section Family

variable {B : Type z} [Category.{h} B] {S : RuleShape.{u}}
  (R : B → RuleData.{u,v} S)
  [records : ∀ b, Groupoid.{w} ((R b).Data S.outputType)]
  (P : ∀ b, RulePresentation (R b))
  (Q : ∀ b, AdmissibleData (R b))
  (localSound : ∀ b, LocallySound (R b) (Q b))
  (relationSound : ∀ b, RelationsSound (P b))
  (raw : ∀ {a b : B}, (a ⟶ b) → RuleMap (R a) (R b))
  (generators : ∀ {a b : B} (f : a ⟶ b),
    RuleComparisonMap (raw f) (P a).graph (P b).graph)
  (relationTransport : ∀ {a b : B} (f : a ⟶ b),
    PreservesRuleRelations (P a) (P b) (generators f))
  (recordMap : ∀ {a b : B}, (a ⟶ b) →
    (R a).Data S.outputType ⥤ (R b).Data S.outputType)
  (recordObjects : ∀ {a b : B} (f : a ⟶ b) x,
    (recordMap f).obj x = (raw f).onData S.outputType x)
  (allowedTransport : ∀ {a b : B} (f : a ⟶ b) x,
    x ∈ Q a S.outputType → (recordMap f).obj x ∈ Q b S.outputType)
  (generatorSound : ∀ {a b : B} (f : a ⟶ b),
    GeneratorTransportSound (generators f) (recordMap f) (recordObjects f))

/-- The individual syntax transport is the quotient functor constructed
from the primitive rule/parameter/generator transport. -/
def ruleSyntaxMap {a b : B} (f : a ⟶ b) : SyntaxGroupoid (P a) ⥤ SyntaxGroupoid (P b) :=
  syntaxTransport (P a) (P b) (generators f) (relationTransport f)

/-- The independent semantic transport restricts the actual record
functor to the independently specified admissibility predicates. -/
def ruleSemanticMap {a b : B} (f : a ⟶ b) :
    AdmissibleGroupoid (R a) (Q a) ⥤ AdmissibleGroupoid (R b) (Q b) :=
  admissibleTransport (Q a) (Q b) (recordMap f) (allowedTransport f)

/-- The comparison square for an individual coefficient or declaration
map is derived from the primitive evaluation square. -/
def ruleEvaluationNaturality {a b : B} (f : a ⟶ b) :
    ruleSyntaxMap R P raw generators relationTransport f ⋙
        evaluationFunctor (P b) (Q b) (localSound b) (relationSound b) ≅
      evaluationFunctor (P a) (Q a) (localSound a) (relationSound a) ⋙
        ruleSemanticMap R Q recordMap allowedTransport f :=
  (evaluationTransportIso (P a) (P b) (Q a) (Q b)
    (localSound a) (localSound b) (relationSound a) (relationSound b)
    (generators f) (relationTransport f) (recordMap f) (recordObjects f)
    (allowedTransport f) (generatorSound f)).symm

end Family

variable {B : Type z} [Category.{h} B] {S : RuleShape.{u}}
  {R : B → RuleData.{u,v} S}
  [records : ∀ a, Groupoid.{w} ((R a).Data S.outputType)]
  {P : ∀ a, RulePresentation (R a)} {Q : ∀ a, AdmissibleData (R a)}

/-- The primitive rule, generator and relation transport of Definition 8.1. -/
structure RuleFamilyTransport (P : ∀ a, RulePresentation (R a)) where
  raw {a b : B} (f : a ⟶ b) : RuleMap (R a) (R b)
  generators {a b : B} (f : a ⟶ b) : RuleComparisonMap (raw f) (P a).graph (P b).graph
  relations {a b : B} (f : a ⟶ b) : PreservesRuleRelations (P a) (P b) (generators f)

variable (T : RuleFamilyTransport P)

/-- The free-word transport before imposing any comparison equations. -/
abbrev RuleFamilyTransport.freeMap {a b : B} (f : a ⟶ b) :=
  (T.generators f).freeFunctor

/-- The unit and composite are individual words at candidates. The required
naturality squares are imposed on generating edges. All three coherence
relations are parallel words before quotienting. -/
structure RuleComparisonWords (T : RuleFamilyTransport P) where
  unit (a : B) (x : FreeRuleGroupoid (P a).graph) : (T.freeMap (𝟙 a)).obj x ⟶ x
  comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : FreeRuleGroupoid (P a).graph) :
    (T.freeMap (f ≫ g)).obj x ⟶ (T.freeMap g).obj ((T.freeMap f).obj x)
  unit_edge (a : B) {x y : RuleVertex (P a).graph} (e : x ⟶ y) :
    let k := Quiver.FreeGroupoid.of (RuleVertex (P a).graph)
    (P a).relation ((T.freeMap (𝟙 a)).map (k.map e) ≫ unit a (k.obj y))
      (unit a (k.obj x) ≫ k.map e)
  comp_edge {a b c : B} (f : a ⟶ b) (g : b ⟶ c) {x y : RuleVertex (P a).graph} (e : x ⟶ y) :
    let k := Quiver.FreeGroupoid.of (RuleVertex (P a).graph)
    (P c).relation ((T.freeMap (f ≫ g)).map (k.map e) ≫ comp f g (k.obj y))
      (comp f g (k.obj x) ≫ (T.freeMap g).map ((T.freeMap f).map (k.map e)))
  left_triangle {a b : B} (f : a ⟶ b) (x : FreeRuleGroupoid (P a).graph) :
    (P b).relation (comp (𝟙 a) f x ≫ (T.freeMap f).map (unit a x))
      (eqToHom (congrArg (fun k : a ⟶ b => (T.freeMap k).obj x) (Category.id_comp f)))
  right_triangle {a b : B} (f : a ⟶ b) (x : FreeRuleGroupoid (P a).graph) :
    (P b).relation (comp f (𝟙 b) x ≫ unit b ((T.freeMap f).obj x))
      (eqToHom (congrArg (fun k : a ⟶ b => (T.freeMap k).obj x) (Category.comp_id f)))
  pentagon {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d)
      (x : FreeRuleGroupoid (P a).graph) :
    (P d).relation (comp (f ≫ g) k x ≫ (T.freeMap k).map (comp f g x))
      (eqToHom (congrArg (fun m : a ⟶ d => (T.freeMap m).obj x) (Category.assoc f g k)) ≫
        comp f (g ≫ k) x ≫ comp g k ((T.freeMap f).obj x))

variable {T} (W : RuleComparisonWords T)

/-- Syntax functor for Definition 8.1. Transport of primitive data and comparison generators
descends to the quotient using preservation of the specified relations. -/
abbrev RuleFamilyTransport.syntaxMap (T : RuleFamilyTransport P) {a b : B} (f : a ⟶ b) :=
  ruleSyntaxMap R P T.raw T.generators T.relations f

/-- Descend the specified unit word. Naturality extends from the edges
through composition, inverses, and the quotient. -/
def RuleComparisonWords.unitIso (a : B) : T.syntaxMap (𝟙 a) ≅ 𝟭 (SyntaxGroupoid (P a)) :=
  NatIso.ofComponents (fun x =>
    asIso ((CategoryTheory.Quotient.functor (P a).relation).map (W.unit a x.as))) (by
      rintro ⟨x⟩ ⟨y⟩ arrow
      refine Quot.inductionOn arrow ?_
      intro word
      let q := CategoryTheory.Quotient.functor (P a).relation
      apply free_groupoid_naturality (T.freeMap (𝟙 a) ⋙ q) ((𝟭 _) ⋙ q)
        (fun v => asIso (q.map (W.unit a v))) ?_ word
      intro x y edge
      have eq := CategoryTheory.Quotient.sound (P a).relation (W.unit_edge a edge)
      simpa only [Functor.map_comp] using eq)

/-- Composition comparison for Definition 8.1. The specified words give invertible components on the
quotient, and their naturality relations assemble them into an isomorphism. -/
def RuleComparisonWords.compIso {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    T.syntaxMap (f ≫ g) ≅ T.syntaxMap f ⋙ T.syntaxMap g :=
  NatIso.ofComponents (fun x =>
    asIso ((CategoryTheory.Quotient.functor (P c).relation).map (W.comp f g x.as))) (by
      rintro ⟨x⟩ ⟨y⟩ arrow
      refine Quot.inductionOn arrow ?_
      intro word
      let q := CategoryTheory.Quotient.functor (P c).relation
      apply free_groupoid_naturality (T.freeMap (f ≫ g) ⋙ q) ((T.freeMap f ⋙ T.freeMap g) ⋙ q)
        (fun v => asIso (q.map (W.comp f g v))) ?_ word
      intro x y edge
      have eq := CategoryTheory.Quotient.sound (P c).relation (W.comp_edge f g edge)
      simpa only [Functor.map_comp] using eq)

/-- On a candidate, equality transport of syntax functors descends the
corresponding equality transport of the free words. -/
private theorem syntaxEqToHom {a b : B} {f g : a ⟶ b} (h : f = g)
    (x : FreeRuleGroupoid (P a).graph) :
    (eqToHom (congrArg (fun k => (T.syntaxMap k).toCatHom) h)).toNatTrans.app ⟨x⟩ =
      (CategoryTheory.Quotient.functor (P b).relation).map
        (eqToHom (congrArg (fun k => (T.freeMap k).obj x) h)) := by
  subst g
  simp
  rfl

/-- Cancelling the two final comparison isomorphisms turns the forward
pentagon into the associativity equation used by the pseudofunctor. -/
private theorem cancelPentagon {C : Type*} [Category* C] {a b c d e : C}
    (h : a ⟶ b) (k : b ⟶ c) (t : a ⟶ d) (i : d ≅ e) (j : e ≅ c)
    (law : h ≫ k = t ≫ i.hom ≫ j.hom) : h ≫ k ≫ j.inv ≫ i.inv = t := by
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    using congrArg (fun m => m ≫ j.inv ≫ i.inv) law

/-- The quotient of the specified comparison relations supplies each coherence
law. A product coefficient/context base includes mixed composites. -/
def generatedSyntaxRuleFamily : Pseudofunctor (LocallyDiscrete B) Cat :=
  LocallyDiscrete.mkPseudofunctor (fun a => Cat.of (SyntaxGroupoid (P a)))
    (fun f => (T.syntaxMap f).toCatHom) (fun a => Cat.Hom.isoMk (W.unitIso a))
    (fun f g => Cat.Hom.isoMk (W.compIso f g))
    (by
      intro a b c d f g k
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      obtain ⟨x⟩ := x
      rw [syntaxEqToHom (T := T) (Category.assoc f g k) x]
      have law := CategoryTheory.Quotient.sound (P d).relation (W.pentagon f g k x)
      simp only [Functor.map_comp] at law
      dsimp [RuleComparisonWords.unitIso, RuleComparisonWords.compIso]
      simp only [Category.id_comp]
      let q := CategoryTheory.Quotient.functor (P d).relation
      exact cancelPentagon _ _ _ (asIso (q.map (W.comp f (g ≫ k) x)))
        (asIso (q.map (W.comp g k ((T.freeMap f).obj x)))) law)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      obtain ⟨x⟩ := x
      rw [syntaxEqToHom (T := T) (Category.id_comp f) x]
      have law := CategoryTheory.Quotient.sound (P b).relation (W.left_triangle f x)
      simp only [Functor.map_comp] at law
      dsimp [RuleComparisonWords.unitIso, RuleComparisonWords.compIso]
      simp only [Category.comp_id]
      exact law)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      obtain ⟨x⟩ := x
      rw [syntaxEqToHom (T := T) (Category.comp_id f) x]
      have law := CategoryTheory.Quotient.sound (P b).relation (W.right_triangle f x)
      simp only [Functor.map_comp] at law
      dsimp [RuleComparisonWords.unitIso, RuleComparisonWords.compIso]
      simp only [Category.comp_id]
      exact law)

/-- The comparison word around a commuting coefficient/context square. It goes
back along the first composite word and forward along the second one. -/
def RuleComparisonWords.interchangeWord {a b c d : B} (f : a ⟶ b) (g : b ⟶ d)
    (i : a ⟶ c) (j : c ⟶ d) (comm : f ≫ g = i ≫ j) (x : FreeRuleGroupoid (P a).graph) :
    (T.freeMap g).obj ((T.freeMap f).obj x) ⟶ (T.freeMap j).obj ((T.freeMap i).obj x) :=
  inv (W.comp f g x) ≫ eqToHom (congrArg (fun m : a ⟶ d => (T.freeMap m).obj x) comm) ≫
    W.comp i j x

/-- The specified interchange relation identifies its word with the two
actual composition comparisons and the equality in the base. -/
theorem RuleComparisonWords.interchange_relation {a b c d : B} (f : a ⟶ b) (g : b ⟶ d)
    (i : a ⟶ c) (j : c ⟶ d) (comm : f ≫ g = i ≫ j) (x : FreeRuleGroupoid (P a).graph)
    (word : (T.freeMap g).obj ((T.freeMap f).obj x) ⟶ (T.freeMap j).obj ((T.freeMap i).obj x))
    (specified : (P d).relation word (W.interchangeWord f g i j comm x)) :
    (CategoryTheory.Quotient.functor (P d).relation).map word =
      (W.compIso f g).inv.app ⟨x⟩ ≫
        eqToHom (congrArg (fun m : a ⟶ d => (T.syntaxMap m).obj ⟨x⟩) comm) ≫
        (W.compIso i j).hom.app ⟨x⟩ := by
  have equal := CategoryTheory.Quotient.sound (P d).relation specified
  simpa [RuleComparisonWords.interchangeWord, RuleComparisonWords.compIso, eqToHom_map] using equal

/-- Definition 8.1 uses the independent pseudofunctor on all records. These
are its primitive transports, their unit/composition isomorphisms and the
componentwise coherence inherited from Setting 7.1. -/
structure RuleRecordTransport (Q : ∀ a, AdmissibleData (R a)) where
  map {a b : B} (f : a ⟶ b) : (R a).Data S.outputType ⥤ (R b).Data S.outputType
  preserves {a b : B} (f : a ⟶ b) (x : (R a).Data S.outputType) :
    x ∈ Q a S.outputType → (map f).obj x ∈ Q b S.outputType
  unit (a : B) : map (𝟙 a) ≅ 𝟭 ((R a).Data S.outputType)
  comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : map (f ≫ g) ≅ map f ⋙ map g
  left_triangle {a b : B} (f : a ⟶ b) (x) :
    (comp (𝟙 a) f).hom.app x ≫ (map f).map ((unit a).hom.app x) =
      eqToHom (congrArg (fun k : a ⟶ b => (map k).obj x) (Category.id_comp f))
  right_triangle {a b : B} (f : a ⟶ b) (x) :
    (comp f (𝟙 b)).hom.app x ≫ (unit b).hom.app ((map f).obj x) =
      eqToHom (congrArg (fun k : a ⟶ b => (map k).obj x) (Category.comp_id f))
  pentagon {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) (x) :
    (comp (f ≫ g) k).hom.app x ≫ (map k).map ((comp f g).hom.app x) =
      eqToHom (congrArg (fun m : a ⟶ d => (map m).obj x) (Category.assoc f g k)) ≫
        (comp f (g ≫ k)).hom.app x ≫ (comp g k).hom.app ((map f).obj x)

variable (A : RuleRecordTransport Q)

/-- Forgetting the admissibility predicate preserves equality transport of
the restricted record functors at every admissible object. -/
private theorem semanticEqToHom {a b : B} {f g : a ⟶ b} (h : f = g)
    (x : AdmissibleGroupoid (R a) (Q a)) :
    ((eqToHom (congrArg (fun k => (ruleSemanticMap R Q A.map A.preserves k).toCatHom) h)).toNatTrans.app x).hom =
      eqToHom (congrArg (fun k => (A.map k).obj x.obj) h) := by
  subst g
  simp
  rfl

/-- Restrict the record pseudofunctor to independently admissible records. -/
def semanticRuleFamily : Pseudofunctor (LocallyDiscrete B) Cat.{w,v} :=
  LocallyDiscrete.mkPseudofunctor (fun a => Cat.of (AdmissibleGroupoid (R a) (Q a)))
    (fun f => (ruleSemanticMap R Q A.map A.preserves f).toCatHom)
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => ObjectProperty.isoMk _ ((A.unit a).app x.obj)) (by
        intro x y m
        apply ObjectProperty.hom_ext
        exact (A.unit a).hom.naturality m.hom)))
    (fun f g => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => ObjectProperty.isoMk _ ((A.comp f g).app x.obj)) (by
        intro x y m
        apply ObjectProperty.hom_ext
        exact (A.comp f g).hom.naturality m.hom)))
    (by
      intro a b c d f g k
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply ObjectProperty.hom_ext
      rw [semanticEqToHom A (Category.assoc f g k) x]
      have law := A.pentagon f g k x.obj
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.associator_hom_app, eqToHom_refl, ruleSemanticMap, Category.id_comp]
      exact cancelPentagon _ _ _ ((A.comp f (g ≫ k)).app x.obj)
        ((A.comp g k).app ((A.map f).obj x.obj)) law)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply ObjectProperty.hom_ext
      rw [semanticEqToHom A (Category.id_comp f) x]
      have law := A.left_triangle f x.obj
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
        eqToHom_refl, ruleSemanticMap, Category.comp_id]
      exact law)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply ObjectProperty.hom_ext
      rw [semanticEqToHom A (Category.comp_id f) x]
      have law := A.right_triangle f x.obj
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
        eqToHom_refl, ruleSemanticMap, Category.comp_id]
      exact law)

/-- On vertices the evaluation comparison is computed from recursive rule
interpretation and the specified transport of raw data. -/
def transportedCandidateComparison {a b : B} (f : a ⟶ b)
    (objects : ∀ x, (A.map f).obj x = (T.raw f).onData S.outputType x)
    (x : FreeRuleGroupoid (P a).graph) :
    (P b).graph.freeEvaluation.obj ((T.freeMap f).obj x) ≅
      (A.map f).obj ((P a).graph.freeEvaluation.obj x) :=
  eqToIso (((T.raw f).eval_candidate x.as.candidate).trans (objects _).symm)

/-- Primitive compatibility in Definition 8.1 is tested before quotienting:
on generators, and on the meanings of the two selected words at each vertex. -/
structure RuleWordMeanings (W : RuleComparisonWords T) (A : RuleRecordTransport Q) where
  objects {a b : B} (f : a ⟶ b) (x) :
    (A.map f).obj x = (T.raw f).onData S.outputType x
  generators {a b : B} (f : a ⟶ b) :
    GeneratorTransportSound (T.generators f) (A.map f) (objects f)
  unit (a : B) (x : FreeRuleGroupoid (P a).graph) :
    (P a).graph.freeEvaluation.map (W.unit a x) =
      (transportedCandidateComparison (T := T) A (𝟙 a) (objects _) x).hom ≫
        (A.unit a).hom.app ((P a).graph.freeEvaluation.obj x)
  comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : FreeRuleGroupoid (P a).graph) :
    (P c).graph.freeEvaluation.map (W.comp f g x) ≫
        (transportedCandidateComparison (T := T) A g (objects _) ((T.freeMap f).obj x)).hom ≫
        (A.map g).map ((transportedCandidateComparison (T := T) A f (objects _) x).hom) =
      (transportedCandidateComparison (T := T) A (f ≫ g) (objects _) x).hom ≫
        (A.comp f g).hom.app ((P a).graph.freeEvaluation.obj x)

/-- Proposition 8.2. The square at each base arrow is the one derived from
the generating rules. Its coherence evaluates the specified raw words. -/
def evaluationPseudonatural (meaning : RuleWordMeanings W A)
    (localSound : ∀ a, LocallySound (R a) (Q a))
    (relationSound : ∀ a, RelationsSound (P a)) :
    FamilyComparison (generatedSyntaxRuleFamily W) (semanticRuleFamily A) where
  app a := evaluationFunctor (P a) (Q a) (localSound a) (relationSound a)
  naturality f := ruleEvaluationNaturality R P Q localSound relationSound
    T.raw T.generators T.relations A.map meaning.objects A.preserves meaning.generators f
  unit := by
    intro a x
    apply ObjectProperty.hom_ext
    exact (meaning.unit a x.as).symm
  composition := by
    intro a b c f g x
    apply ObjectProperty.hom_ext
    exact (meaning.comp f g x.as).symm

/-- The same evaluation is a mathlib strong transformation on the common
universe lifts of the actual syntax and admissible-record categories. -/
def evaluationStrongTransformation (meaning : RuleWordMeanings W A)
    (localSound : ∀ a, LocallySound (R a) (Q a))
    (relationSound : ∀ a, RelationsSound (P a)) :=
  (evaluationPseudonatural W A meaning localSound relationSound).asSmallStrong

end SHIGURE.ConstrainedChanges
