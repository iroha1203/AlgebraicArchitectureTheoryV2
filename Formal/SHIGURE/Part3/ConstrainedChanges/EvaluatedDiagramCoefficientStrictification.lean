import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramRecordEquivalence

/-! # Identification-aware strictification of original coefficient records

Original admissible record families retain their complete witnesses. The fixed
diagram over R generates the fixed family. The original evaluation is defined
on the record/fixed-identification fiber and is restricted by a genuine
subfunctor. The constructed D1 strictification supplies every fiber equivalence.

Implementation notes: the original record and evaluation comparisons are input
data of Sections 8.1 and 8.8; no strict family or completed equivalence is input.
Existing endpointChangeFamily, conditionalChangeFamily and equivalentFiberFamily
supply family transport, units, compositors and their coherence. Each strict
transport reads the original record, transports it, then restores its strict
hatted display. The original α dependence and subset witness are retained.
-/

universe r j hj k hk u v c hc e
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] strictExpandedDiagramRecordsGroupoid

variable {R : Type r} [CommRing R]
  (M : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (Records : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{hc,c})
  [∀ S : CommAlgCat.{r} R, IsGroupoid (Records.obj (.mk S))]
  (Φ : FamilyComparison Records (diagramGroupoidFamily M J))
  (ι : K ⥤ J) (fixed : K ⥤ M.obj (.mk (CommAlgCat.of R R)))

/-- The original record fibers inherit the existing category's inverses; no record is quotiented. -/
local instance originalCoefficientRecordGroupoid (S : CommAlgCat.{r} R) :
    Groupoid (Records.obj (.mk S)) := Groupoid.ofIsGroupoid

/-- The independent original records with their actual fixed identifications, over every coefficient algebra. -/
def coefficientDiagramRecordEndpointFamily :=
  endpointChangeFamily Records (diagramGroupoidFamily M K)
    (Φ.comp (diagramRestrictionFamilyComparison M J ι))
    (coefficientRealizationPoint (diagramGroupoidFamily M K) (Core.mk fixed))

/-- Each original fiber is the native original record/fixed-identification fiber of the actual semantic diagram. -/
theorem coefficientDiagramRecordEndpointFamily_obj (S : CommAlgCat.{r} R) :
    (coefficientDiagramRecordEndpointFamily M Records Φ ι fixed).obj (.mk S) =
      Cat.of (OriginalDiagramRecordFiber ι
        (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S)) := rfl

variable (E : CommAlgCat.{r} R ⥤ Type e) (V : Subfunctor E)
  (ev : FamilyComparison (coefficientDiagramRecordEndpointFamily M Records Φ ι fixed) (discreteValueFamily E))

/-- Impose the original identification-dependent evaluation condition on all original coefficient records. -/
def coefficientEvaluatedDiagramRecordFamily :=
  conditionalChangeFamily Records (diagramGroupoidFamily M K)
    (Φ.comp (diagramRestrictionFamilyComparison M J ι))
    (coefficientRealizationPoint (diagramGroupoidFamily M K) (Core.mk fixed)) E V ev

/-- The strict hatted fiber retains original record, actual D, θ, displayed strict α and the original evaluation-subset witness. -/
abbrev StrictCoefficientDiagramRecordFiber (S : CommAlgCat.{r} R) :=
  EvaluatedFiber
    ((IsStrictExpandedDiagram ι
      (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S)).ι ⋙
        expandedDiagramEvaluation ι
          (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S) (ev.app S))
    (V.obj S)

/-- The displayed strict D and its complete α are actual objects of source4's coefficient completion family. -/
def strictCoefficientDiagramDisplayedCompletion (S : CommAlgCat.{r} R)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    (coefficientDiagramCompletionFamily M ι fixed).obj (.mk S) := x.fst.obj.snd

/-- The actual displayed completion satisfies the original D1 strict predicate, rather than a replacement predicate. -/
theorem strictCoefficientDiagramDisplayedCompletion_strict (S : CommAlgCat.{r} R)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    IsStrictDiagramCompletion ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)
      (strictCoefficientDiagramDisplayedCompletion M Records Φ ι fixed E V ev S x) := x.fst.property

variable (hinj : Function.Injective ι.obj)

/-- Generate strict-hatted/original-record equivalence from actual D1 replacement and original record expansion at every coefficient. -/
def strictCoefficientDiagramRecordEquivalence (S : CommAlgCat.{r} R) :
    StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S ≌
      (coefficientEvaluatedDiagramRecordFamily M Records Φ ι fixed E V ev).obj (.mk S) :=
  originalEvaluatedDiagramStrictificationEquivalence ι
    (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S) hinj (ev.app S) (V.obj S)

/-- Actual strict coefficient transport is generated from the constructed fiber equivalences and original conditional transport. -/
def strictEvaluatedDiagramCoefficientFamily :=
  equivalentFiberFamily (coefficientEvaluatedDiagramRecordFamily M Records Φ ι fixed E V ev)
    (fun S => Cat.of (StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S))
    (strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj)

/-- Read strict hatted records pseudonaturally through their original composite fixed identification. -/
def strictEvaluatedDiagramCoefficientEvaluation :
    FamilyComparison (strictEvaluatedDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj)
      (coefficientEvaluatedDiagramRecordFamily M Records Φ ι fixed E V ev) :=
  equivalentFiberEvaluation (coefficientEvaluatedDiagramRecordFamily M Records Φ ι fixed E V ev)
    (fun S => Cat.of (StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S))
    (strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj)

/-- Restore the strict display pseudonaturally; all unit/composition cells are the existing derived comparison cells. -/
def strictEvaluatedDiagramCoefficientRestoration :
    FamilyComparison (coefficientEvaluatedDiagramRecordFamily M Records Φ ι fixed E V ev)
      (strictEvaluatedDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj) :=
  equivalentFiberRestoration (coefficientEvaluatedDiagramRecordFamily M Records Φ ι fixed E V ev)
    (fun S => Cat.of (StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S))
    (strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj)

/-- Reading a strict display keeps its original independent record, including every admissibility witness. -/
theorem strictEvaluatedDiagramCoefficient_record (S : CommAlgCat.{r} R)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    (((strictEvaluatedDiagramCoefficientEvaluation M Records Φ ι fixed E V ev hinj).app S).obj x).fst.fst =
      x.fst.obj.fst := rfl

/-- The full recovered fixed identification is θ restricted to the original fixed shape followed by displayed α. -/
theorem strictEvaluatedDiagramCoefficient_identification (S : CommAlgCat.{r} R)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    (((strictEvaluatedDiagramCoefficientEvaluation M Records Φ ι fixed E V ev hinj).app S).obj x).fst.iso =
      (diagramRestriction ι).mapIso x.fst.obj.iso ≪≫ x.fst.obj.snd.iso := rfl

/-- Every original comparison γ is read literally from the hatted comparison, without replacing or forgetting its witness. -/
theorem strictEvaluatedDiagramCoefficient_map_record (S : CommAlgCat.{r} R)
    {x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S} (f : x ⟶ y) :
    (((strictEvaluatedDiagramCoefficientEvaluation M Records Φ ι fixed E V ev hinj).app S).map f).fst.fst =
      f.fst.hom.fst := rfl

/-- Every strict coefficient transport uses the same original record transport. -/
theorem strictEvaluatedDiagramCoefficient_transport_record {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    ((((strictEvaluatedDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj).map f.toLoc).toFunctor.obj x).fst.obj.fst) =
      (Records.map f.toLoc).toFunctor.obj x.fst.obj.fst := rfl

/-- Coefficient transport keeps the original subfunctor's mapped value and membership witness. -/
theorem strictEvaluatedDiagramCoefficient_transport_value {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    ((((strictEvaluatedDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj).map f.toLoc).toFunctor.obj x).snd.as.val) =
      E.map f x.snd.as.val := rfl

/-- The constructed equivalence recovers every complete original comparison, not merely its underlying state component. -/
def strictEvaluatedDiagramCoefficientHomEquiv (S : CommAlgCat.{r} R)
    (x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    (x ⟶ y) ≃
      (((strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj x) ⟶
        ((strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj y)) :=
  (strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj S).fullyFaithfulFunctor.homEquiv

/-- Reading and restoring retains the entire hatted comparison, including every record witness. -/
theorem strictEvaluatedDiagramCoefficientHomEquiv_left_inverse (S : CommAlgCat.{r} R)
    {x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S} (f : x ⟶ y) :
    (strictEvaluatedDiagramCoefficientHomEquiv M Records Φ ι fixed E V ev hinj S x y).symm
      (strictEvaluatedDiagramCoefficientHomEquiv M Records Φ ι fixed E V ev hinj S x y f) = f :=
  (strictEvaluatedDiagramCoefficientHomEquiv M Records Φ ι fixed E V ev hinj S x y).symm_apply_apply f

/-- Restoring and reading retains the entire independent original comparison in the opposite inverse direction. -/
theorem strictEvaluatedDiagramCoefficientHomEquiv_right_inverse (S : CommAlgCat.{r} R)
    {x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S}
    (f : (strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj x ⟶
      (strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj y) :
    strictEvaluatedDiagramCoefficientHomEquiv M Records Φ ι fixed E V ev hinj S x y
      ((strictEvaluatedDiagramCoefficientHomEquiv M Records Φ ι fixed E V ev hinj S x y).symm f) = f :=
  (strictEvaluatedDiagramCoefficientHomEquiv M Records Φ ι fixed E V ev hinj S x y).apply_symm_apply f

end SHIGURE.ConstrainedChanges
