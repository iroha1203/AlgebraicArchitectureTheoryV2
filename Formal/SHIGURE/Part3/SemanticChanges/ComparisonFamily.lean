import Formal.SHIGURE.Part3.SemanticChanges.ComparisonPresentation
import Formal.SHIGURE.Part3.SemanticChanges.WrittenComparisonInterpretation
import Formal.SHIGURE.Part2.Schemes.PseudofunctorFiberTransport

/-!
# Coherent families of primitive comparison presentations

Theorem 7.6's primitive readout equivalences transport the actual semantic
coefficient/context pseudofunctor onto the mixed interpretation groupoids.
The unit, composition and evaluation comparisons are the existing Part II
fiber-transport construction, including its coherence proofs.

## Implementation notes

The input equivalences are the primitive readouts proved in the comparison
modules, not new assumptions that replace Theorem 7.6. This generic adapter
exists to retain all coherence once those actual equivalences are supplied.
For a specified pair of endpoint functors, `liftedTransport_forgetIso`
compares the individual lift with the action `L(h) ≫ χ`. The coherent
action of the given coefficient-theory family, including changes of
interpretation and the actual declaration functors, is constructed in
`PrimitiveIndexedTransport`.
-/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe b bh ch c u v w t₀ t₁ h d l z

namespace SHIGURE.SemanticChanges

variable {B : Type b} [Category.{bh} B]
variable (P : Pseudofunctor (LocallyDiscrete B) Cat.{ch,c})
variable (Cmp : B → Type c) [∀ b, Category.{ch} (Cmp b)]
variable (readout : ∀ b, Cmp b ≌ P.obj (.mk b))

/-- The complete mixed-presentation family, with coefficient/context unit,
composition and interchange comparisons inherited by actual equivalence. -/
noncomputable def comparisonFamily : Pseudofunctor (LocallyDiscrete B) Cat.{ch,c} :=
  SchemeDescent.FiberTransport.pseudofunctor P Cmp (fun b => (readout b).symm)

/-- Evaluation of primitive presentations is a single coherent strong
transformation, rather than separate unrelated fiberwise equivalences. -/
noncomputable def comparisonEvaluation : comparisonFamily P Cmp readout ⟶ P :=
  SchemeDescent.FiberTransport.inverse P Cmp (fun b => (readout b).symm)

/-- The component is the actual primitive readout functor. -/
theorem comparisonEvaluation_component (b : B) :
    ((comparisonEvaluation P Cmp readout).app (.mk b)).toFunctor = (readout b).functor := rfl

/-- Primitive transport evaluates exactly to semantic transport, coherently
for every coefficient/context arrow. -/
noncomputable def comparisonEvaluation_naturality {b b' : B} (f : b ⟶ b') :
    ((comparisonFamily P Cmp readout).map f.toLoc).toFunctor ⋙ (readout b').functor ≅
      (readout b).functor ⋙ (P.map f.toLoc).toFunctor :=
  Cat.Hom.toNatIso ((comparisonEvaluation P Cmp readout).naturality f.toLoc)

/-- Every evaluation component is an equivalence because it is the specified
primitive readout equivalence, with no additional material premise. -/
theorem comparisonEvaluation_component_isEquivalence (b : B) :
    (((comparisonEvaluation P Cmp readout).app (.mk b)).toFunctor).IsEquivalence :=
  (readout b).isEquivalence_functor

end SHIGURE.SemanticChanges

namespace SHIGURE.SemanticChanges

/-- The primitive data of one actual comparison fiber in Setting 7.1.
The fixed mode interprets the chosen representative and identifies each
evaluated program with its corresponding pullback primitive. -/
structure ReindexedComparisonFiber where
  /-- The independent source vocabulary. -/
  sourceSignature : Signature.{u}
  /-- The independent target vocabulary. -/
  targetSignature : Signature.{u}
  /-- The allowable carrier objects and maps at these coefficients. -/
  carrier : Cat.{v,w}
  /-- Independently admitted source models. -/
  sourceObject : Type t₀
  /-- Independently admitted target models. -/
  targetObject : Type t₁
  /-- The actual source primitive evaluation rule. -/
  sourceRule : StructureRule.{u,v,w,t₀,h,d} sourceSignature carrier sourceObject
  /-- The actual target primitive evaluation rule. -/
  targetRule : StructureRule.{u,v,w,t₁,h,d} targetSignature carrier targetObject
  /-- Actual theory pullback on the independently admitted models and all maps. -/
  pullback : targetRule.Category ⥤ sourceRule.Category
  /-- The sort component of the permitted interpretation. -/
  onSort : sourceSignature.SortType → targetSignature.SortType
  /-- The common fixed primitive declarations. -/
  shared : SharedSignature sourceSignature targetSignature
  /-- The shared declarations are genuine closed subsignatures. -/
  closed : shared.IsSubsignature
  /-- Setting 7.1's actual carrier reindexing equality. -/
  carrierEq : PullbackCarrierIdentification sourceRule targetRule pullback onSort
  /-- The mode's written target language and its actual endpoint interpretation. -/
  language : PrimitiveProgramLanguage.{u,l} targetSignature
  /-- Evaluation in the independent target model. -/
  evaluation : TargetProgramEvaluation targetRule language
  /-- The permitted representative type and its extraction of typed syntax. -/
  syntaxData : RuleTranslationSyntax.{u,l,z} sourceSignature targetSignature language
  /-- The chosen representative, its named fixed data, and its primitive agreement. -/
  written : WrittenRuleInterpretation sourceRule targetRule pullback onSort shared carrierEq evaluation syntaxData
  /-- Endpoint maps have the fixed-sort components required by Definition 2.2. -/
  fixedMaps : EndpointMapsFixShared sourceRule shared

namespace ReindexedComparisonFiber

variable (D : ReindexedComparisonFiber)

/-- The actual semantic comparison fiber, with independent endpoints. -/
abbrev semanticCategory : Cat := Cat.of (Core (Comma (𝟭 D.sourceRule.Category) D.pullback))

/-- The actual interpretations of new `H_s` symbols and their comparison squares. -/
noncomputable abbrev primitiveCategory : Cat := Cat.of
  D.written.Comparisons

/-- Evaluation of the actual reindexed primitive symbols. -/
noncomputable def readout : D.primitiveCategory ⥤ D.semanticCategory :=
  D.written.readout

/-- The existing concrete readout theorem supplies equivalence; it is not
an input to the family constructor. -/
theorem readout_isEquivalence : D.readout.IsEquivalence :=
  D.written.readout_isEquivalence D.fixedMaps

/-- The actual primitive evaluation equivalence, generated from the proved
reindexed readout theorem and the original Setting 7.1 data. -/
noncomputable def readoutEquivalence : D.primitiveCategory ≌ D.semanticCategory :=
  letI := D.readout_isEquivalence
  D.readout.asEquivalence

/-- Forget only the explicit target-carrier reindexing, retaining the
primitive maps and every comparison in the original mixed interpretation API. -/
noncomputable def forgetToMixed : D.primitiveCategory ⥤ MixedGroupoid D.sourceRule D.pullback where
  obj x := D.written.readMixed x
  map f := InducedCategory.homMk f.hom
  map_id := by
    intro X
    rfl
  map_comp := by
    intro X Y Z f g
    rfl

variable (E : ReindexedComparisonFiber)
variable (L : D.sourceRule.Category ⥤ E.sourceRule.Category)
variable (R : D.targetRule.Category ⥤ E.targetRule.Category)
variable (χ : D.pullback ⋙ L ≅ R ⋙ E.pullback)

/-- Coefficient or declaration transport lifted through the actual derived
readout equivalences, with semantic map `L(h) ≫ χ`. -/
noncomputable def liftedTransport : D.primitiveCategory ⥤ E.primitiveCategory :=
  D.readoutEquivalence.functor ⋙
    (commaTransport D.sourceRule E.sourceRule D.pullback E.pullback L R χ).core ⋙
      E.readoutEquivalence.inverse

/-- The lift constructed from the actual readouts agrees naturally with the
existing direct `mixedTransport` of the primitive maps, not merely with an
unrelated functor between equivalent abstract categories. -/
noncomputable def liftedTransport_forgetIso :
    D.liftedTransport E L R χ ⋙ E.forgetToMixed ≅
      D.forgetToMixed ⋙ mixedTransport D.sourceRule E.sourceRule D.pullback E.pullback L R χ :=
  NatIso.ofComponents (fun X => InducedCategory.isoMk
    (E.readoutEquivalence.counitIso.app
      (((commaTransport D.sourceRule E.sourceRule D.pullback E.pullback L R χ).core).obj
        (D.readout.obj X)))) (by
    intro X Y f
    apply InducedCategory.hom_ext
    exact E.readoutEquivalence.counitIso.hom.naturality
      (((commaTransport D.sourceRule E.sourceRule D.pullback E.pullback L R χ).core).map
        (D.readout.map f)))

end ReindexedComparisonFiber

section ReindexedFamilies

variable {B : Type b} [Category.{bh} B]
variable (fibers : B → ReindexedComparisonFiber)
variable (P : Pseudofunctor (LocallyDiscrete B) Cat)
variable (fiber_eq : ∀ b : B, P.obj (.mk b) = (fibers b).semanticCategory)

/-- Identify the semantic fiber by its specified type equality and apply
the existing reindexed readout equivalence. No equivalence is supplied by a
caller: the primitive readout equivalence is derived for the selected representative. -/
noncomputable def reindexedFamilyReadout (b : B) : (fibers b).primitiveCategory ≌ P.obj (.mk b) :=
  (fibers b).readoutEquivalence.trans (Cat.equivOfIso (eqToIso (fiber_eq b).symm))

/-- Transport an externally specified pseudofunctor onto the primitive
fibers along their readouts. Here the base-arrow action is precisely the
input action of `P`; the equality identifies its object categories. -/
noncomputable def reindexedComparisonFamily : Pseudofunctor (LocallyDiscrete B) Cat :=
  comparisonFamily P (fun b => (fibers b).primitiveCategory) (reindexedFamilyReadout fibers P fiber_eq)

/-- Actual primitive evaluation is coherently pseudonatural for the given
coefficient/context semantics, using the generated equivalences above. -/
noncomputable def reindexedComparisonEvaluation : reindexedComparisonFamily fibers P fiber_eq ⟶ P :=
  comparisonEvaluation P (fun b => (fibers b).primitiveCategory) (reindexedFamilyReadout fibers P fiber_eq)

/-- Each evaluation component reads the written primitive programs, followed
only by the specified semantic-fiber type identification. -/
theorem reindexedComparisonEvaluation_component (b : B) :
    ((reindexedComparisonEvaluation fibers P fiber_eq).app (.mk b)).toFunctor =
      (fibers b).readout ⋙ (eqToHom (fiber_eq b).symm).toFunctor := rfl

/-- Naturality with respect to the input action of `P`, with the unit
and composition coherence of the transported strong transformation. -/
noncomputable def reindexedComparisonEvaluation_naturality {b b' : B} (f : b ⟶ b') :
    ((reindexedComparisonFamily fibers P fiber_eq).map f.toLoc).toFunctor ⋙
      (reindexedFamilyReadout fibers P fiber_eq b').functor ≅
      (reindexedFamilyReadout fibers P fiber_eq b).functor ⋙ (P.map f.toLoc).toFunctor :=
  Cat.Hom.toNatIso ((reindexedComparisonEvaluation fibers P fiber_eq).naturality f.toLoc)

end ReindexedFamilies

end SHIGURE.SemanticChanges
