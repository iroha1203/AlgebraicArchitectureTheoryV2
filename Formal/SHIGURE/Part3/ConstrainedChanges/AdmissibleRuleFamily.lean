import Formal.SHIGURE.Part3.ConstrainedChanges.RulePseudofunctor

/-! # The admissibility entrance of Definition 8.1

The independent predicates on every data type are preserved by primitive
transport, and the output predicate is invariant under actual record
comparisons. Output-only evaluation utilities remain available separately.

## Implementation notes

The raw semantic action contains no admissibility predicate. Its restriction
to admissible output records is constructed from preservation on every type
and the agreement with the primitive object map. The comparison-invariance
condition constructs replete target records and their actual comparisons.
The soundness hypotheses of Proposition 8.2 are supplied only when evaluation
is assembled, rather than being fields of the Definition 8.1 entrance.
-/

universe u v w z h

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Bicategory

/-- Definition 8.1 requires primitive transport to preserve the independent
admissibility predicates on every type, including types unused by rules. -/
def RuleMap.PreservesAdmissible {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    (f : RuleMap R R') (Q : AdmissibleData R) (Q' : AdmissibleData R') : Prop :=
  ∀ i x, x ∈ Q i → f.onData i x ∈ Q' i

/-- Every type has an induced map on admissible data, constructed from the
primitive map and the all-types preservation condition of Definition 8.1. -/
def RuleMap.mapAdmissibleData {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    (f : RuleMap R R') {Q : AdmissibleData R} {Q' : AdmissibleData R'}
    (preserves : f.PreservesAdmissible Q Q') (i : S.TypeName) :
    {x // x ∈ Q i} → {x // x ∈ Q' i} :=
  fun x => ⟨f.onData i x.val, preserves i x.val x.property⟩

/-- Projection API for the induced map on any admissible data type. -/
@[simp]
theorem RuleMap.mapAdmissibleData_val {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    (f : RuleMap R R') {Q : AdmissibleData R} {Q' : AdmissibleData R'}
    (preserves : f.PreservesAdmissible Q Q') (i : S.TypeName) (x : {x // x ∈ Q i}) :
    (f.mapAdmissibleData preserves i x).val = f.onData i x.val := rfl

variable {B : Type z} [Category.{h} B] {S : RuleShape.{u}}
  {R : B → RuleData.{u,v} S}
  [records : ∀ a, Groupoid.{w} ((R a).Data S.outputType)]
  {P : ∀ a, RulePresentation (R a)} {Q : ∀ a, AdmissibleData (R a)}

/-- The two independent admissibility requirements of Definition 8.1.
The syntax transports remain the original primitive data of `T`. -/
structure RuleAdmissibility (T : RuleFamilyTransport P)
    (Q : ∀ a, AdmissibleData (R a)) : Prop where
  invariant (a : B) : ComparisonInvariant (R a) (Q a)
  transport {a b : B} (f : a ⟶ b) : (T.raw f).PreservesAdmissible (Q a) (Q b)

variable {T : RuleFamilyTransport P} (H : RuleAdmissibility T Q)

/-- The family entrance transports admissible data on every type; this
includes the auxiliary types that do not occur in closed output syntax. -/
def RuleAdmissibility.mapAdmissibleData (H : RuleAdmissibility T Q) {a b : B} (f : a ⟶ b) (i : S.TypeName) :
    {x // x ∈ Q a i} → {x // x ∈ Q b i} :=
  (T.raw f).mapAdmissibleData (H.transport f) i

/-- Projection API exposing the raw action on each admissible type. -/
@[simp]
theorem RuleAdmissibility.mapAdmissibleData_val (H : RuleAdmissibility T Q) {a b : B} (f : a ⟶ b)
    (i : S.TypeName) (x : {x // x ∈ Q a i}) :
    (H.mapAdmissibleData f i x).val = (T.raw f).onData i x.val := rfl

/-- Comparison invariance is used to transport output admissibility along
an actual record comparison, independently of syntactic generation. -/
theorem RuleAdmissibility.transportRecordAlongComparison (H : RuleAdmissibility T Q) (a : B)
    {x y : (R a).Data S.outputType} (comparison : x ⟶ y)
    (allowed : x ∈ Q a S.outputType) : y ∈ Q a S.outputType :=
  ((H.invariant a) comparison).mp allowed

/-- Repletion of the admissible record groupoid: the target of an actual
comparison from an admissible record is itself an admissible record. -/
def RuleAdmissibility.repleteRecord (H : RuleAdmissibility T Q) (a : B) (x : AdmissibleGroupoid (R a) (Q a))
    {y : (R a).Data S.outputType} (comparison : x.obj ⟶ y) :
    AdmissibleGroupoid (R a) (Q a) :=
  ⟨y, H.transportRecordAlongComparison a comparison x.property⟩

/-- Repletion retains the independently given target record. -/
@[simp]
theorem RuleAdmissibility.repleteRecord_obj (H : RuleAdmissibility T Q) (a : B) (x : AdmissibleGroupoid (R a) (Q a))
    {y : (R a).Data S.outputType} (comparison : x.obj ⟶ y) :
    (H.repleteRecord a x comparison).obj = y := rfl

/-- The original comparison lifts to the replete admissible groupoid;
comparison invariance supplies only the target admissibility proof. -/
def RuleAdmissibility.liftComparison (H : RuleAdmissibility T Q) (a : B) (x : AdmissibleGroupoid (R a) (Q a))
    {y : (R a).Data S.outputType} (comparison : x.obj ⟶ y) :
    x ⟶ H.repleteRecord a x comparison :=
  ObjectProperty.homMk comparison

/-- Repletion preserves the original comparison, including nonidentity
stabilizers of an output record. -/
@[simp]
theorem RuleAdmissibility.liftComparison_hom (H : RuleAdmissibility T Q) (a : B)
    (x : AdmissibleGroupoid (R a) (Q a)) {y : (R a).Data S.outputType}
    (comparison : x.obj ⟶ y) : (H.liftComparison a x comparison).hom = comparison := rfl

/-- Raw record transport from Setting 7.1, independent of every Q.
Its fields are the original record functors and their coherent comparisons;
restriction below constructs the admissibility preservation field. -/
structure RawRuleRecordTransport (R : B → RuleData.{u,v} S)
    [∀ a, Groupoid.{w} ((R a).Data S.outputType)] where
  map {a b : B} (f : a ⟶ b) : (R a).Data S.outputType ⥤ (R b).Data S.outputType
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

/-- Forgetting an existing restriction produces the original raw action;
this does not assume that any new admissibility predicate is preserved. -/
def RuleRecordTransport.toRaw (A : RuleRecordTransport Q) : RawRuleRecordTransport R where
  map := A.map
  unit := A.unit
  comp := A.comp
  left_triangle := A.left_triangle
  right_triangle := A.right_triangle
  pentagon := A.pentagon

/-- The unrestricted record action is an instance of the existing utility.
Preservation of the universal predicate is constructed automatically. -/
def RawRuleRecordTransport.toUniv (A : RawRuleRecordTransport R) :
    RuleRecordTransport (R := R) (fun _ _ => Set.univ) where
  map := A.map
  preserves _ _ _ := Set.mem_univ _
  unit := A.unit
  comp := A.comp
  left_triangle := A.left_triangle
  right_triangle := A.right_triangle
  pentagon := A.pentagon

/-- Restrict the raw action to output records. Its preservation equation is
derived from all-types primitive preservation, so no output-only certificate
is required from the caller. -/
def RawRuleRecordTransport.restrict (A : RawRuleRecordTransport R)
    (H : RuleAdmissibility T Q)
    (objects : ∀ {a b : B} (f : a ⟶ b) x,
      (A.map f).obj x = (T.raw f).onData S.outputType x) : RuleRecordTransport Q where
  map := A.map
  preserves f x allowed := by
    rw [objects f x]
    exact H.transport f S.outputType x allowed
  unit := A.unit
  comp := A.comp
  left_triangle := A.left_triangle
  right_triangle := A.right_triangle
  pentagon := A.pentagon

/-- Projection API: restriction leaves the independent record functor
unchanged and changes only its admissibility proof. -/
@[simp]
theorem RawRuleRecordTransport.restrict_map (A : RawRuleRecordTransport R)
    (H : RuleAdmissibility T Q)
    (objects : ∀ {a b : B} (f : a ⟶ b) x,
      (A.map f).obj x = (T.raw f).onData S.outputType x)
    {a b : B} (f : a ⟶ b) : (A.restrict H objects).map f = A.map f := rfl

/-- Definition 8.1 supplies the admissible semantic family from the raw
record action and the all-types preservation law. -/
def RuleAdmissibility.semanticFamily (H : RuleAdmissibility T Q) (A : RawRuleRecordTransport R)
    (objects : ∀ {a b : B} (f : a ⟶ b) x,
      (A.map f).obj x = (T.raw f).onData S.outputType x) :
    Pseudofunctor (LocallyDiscrete B) Cat.{w,v} :=
  semanticRuleFamily (A.restrict H objects)

/-- Proposition 8.2 through the actual Definition 8.1 entrance. Only local
rule soundness and designated-relation soundness are additional evaluation
hypotheses; output preservation is constructed from the all-types law. -/
def RuleAdmissibility.evaluationPseudonatural (H : RuleAdmissibility T Q) (W : RuleComparisonWords T)
    (A : RawRuleRecordTransport R)
    (objects : ∀ {a b : B} (f : a ⟶ b) x,
      (A.map f).obj x = (T.raw f).onData S.outputType x)
    (meaning : RuleWordMeanings W (A.restrict H objects))
    (localSound : ∀ a, LocallySound (R a) (Q a))
    (relationSound : ∀ a, RelationsSound (P a)) :
    FamilyComparison (generatedSyntaxRuleFamily W) (H.semanticFamily A objects) :=
  SHIGURE.ConstrainedChanges.evaluationPseudonatural W (A.restrict H objects)
    meaning localSound relationSound

end SHIGURE.ConstrainedChanges
