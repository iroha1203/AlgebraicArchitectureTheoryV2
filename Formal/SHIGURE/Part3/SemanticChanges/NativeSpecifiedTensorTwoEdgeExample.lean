import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeData

/-! # The two actual fixed specified tensor changes

The two original arrows collapse one free sort and act by different scalar maps
on the other. They enter the native total category with the original relation,
partial domain and value, and the whole shared primitive datum.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
open CategoryTheory TensorRealization

/-- The finite theory index also used by the ordinary tensor fixture. -/
abbrev Index := NativeFixedTotalGate.Index.{0}

/-- The integral coefficient algebra of the original specified model. -/
abbrev scalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ

/-- Theorem 7.7 specified fixture. The singleton theory index lets both state changes vary
independently of the interpretation label. -/
def index : Index := ⟨PUnit.unit⟩

/-- The original allowed theory index retains the actual specified presentation. -/
def theories : Index ⥤ Specified.Presentation ℤ := (Functor.const Index).obj theory

/-- Read the original fixed vocabulary at each allowed index. -/
def names (i : Index) : Subsignature NativeGateExamples.fixedSignature (theories.obj i).signature :=
  keptNames

/-- The written interpretation at the original index is the specified identity. -/
def representative {i l : Index} (_ : i ⟶ l) : Specified.Interpretation (theories.obj i) (theories.obj l) :=
  Specified.Interpretation.id theory

/-- The actual arrow of the written identity is the indexed theory arrow. -/
theorem representative_eq {i l : Index} (f : i ⟶ l) : (representative f).arrow = theories.map f := rfl

/-- Recover the actual comparison on the entire named total program from its original right unit. -/
def kept {i l : Index} (f : i ⟶ l) : TensorTheory.ComparisonWitness
    ((representative f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program :=
  Classical.choice (Quotient.exact (show
    (RawShared.inclusion (names i)).program.arrow ≫ (representative f).program.arrow =
      (RawShared.inclusion (names l)).program.arrow from Category.comp_id _))

/-- The retained vocabulary has no relation names to change. -/
theorem keptRelations {i l : Index} (f : i ⟶ l) (r : NativeGateExamples.fixedSignature.Rel) :
    (representative f).relation ((names i).val.onRel r) = (names l).val.onRel r := nomatch r

/-- The retained vocabulary has no partial names to change. -/
theorem keptPartials {i l : Index} (f : i ⟶ l) (p : NativeGateExamples.fixedSignature.Partial) :
    (representative f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p := nomatch p

/-- The actual specified total fiber at an admissible whole shared diagram. -/
abbrev Fixed (R : CommAlgCat.{0} ℤ)
    (data : AdmissibleDiagrams R NativeGateExamples.fixedSignature) :=
  Specified.FixedTotal theories names (@representative) (@representative_eq) (@kept)
    (@keptRelations) (@keptPartials) R data.obj

/-- The original whole fiber at the integral shared datum. -/
abbrev OriginalFixed := Fixed scalars (sharedData scalars)

/-- The inclusion forgets only that the whole shared diagram is fixed. -/
def ambientInclusion (R : CommAlgCat.{0} ℤ)
    (data : AdmissibleDiagrams R NativeGateExamples.fixedSignature) :
    Fixed R data ⥤ TotalCategory (mixedSemantics theories R) :=
  Functor.Fiber.fiberInclusion

/-- This original specified model is a whole object of the all-theory fixed total. -/
def object : OriginalFixed :=
  Specified.fixedTotalObject theories names (@representative) (@representative_eq) (@kept)
    (@keptRelations) (@keptPartials) scalars (sharedData scalars).obj index (fixedObject scalars)

/-- Each original state retains the complete relation, domain, partial-value and fixed-data conditions. -/
def originalEdge (a : ℤ) : object ⟶ object :=
  Specified.fixedTotalVertical theories names (@representative) (@representative_eq) (@kept)
    (@keptRelations) (@keptPartials) scalars (sharedData scalars).obj index (fixedMap scalars 0 a)

/-- An ambient total isomorphism has an injective original state map on the collapsing sort. -/
private theorem isIso_state_injective (f : object.val ⟶ object.val) [IsIso f] :
    Function.Injective ((f.fiber.hom.val (some false)).hom) := by
  let e := asIso f
  change Function.Injective ((e.hom.fiber.hom.val (some false)).hom)
  rw [← TotalEndpointIso.ofIso_stateIso_hom e]
  let k := (TotalEndpointIso.ofIso e).stateIso
  refine Function.LeftInverse.injective (g := (k.inv.hom.val (some false)).hom) ?_
  intro x
  exact congrArg (fun g => (g.hom.val (some false)).hom x) k.hom_inv_id

/-- The original state collapses a free carrier even when the fixed-data condition is forgotten. -/
theorem ambientOriginalEdge_noninvertible (a : ℤ) :
    ¬ IsIso ((ambientInclusion scalars (sharedData scalars)).map (originalEdge a)) := by
  intro h
  letI : IsIso (originalEdge a).val := h
  apply collapsedCarrier_notInjective a
  intro x y same
  apply isIso_state_injective (originalEdge a).val
  exact congrArg
    (fun z : ℤ => ((((Specified.mixedModels theories scalars).toPseudoFunctor'.mapId
      (.mk (Opposite.op index))).inv.toNatTrans.app (fixedObject scalars).val).hom.val (some false)).hom z)
    same

/-- The original edge of the whole fixed fiber is noninvertible. -/
theorem originalEdge_noninvertible (a : ℤ) : ¬ IsIso (originalEdge a) := by
  intro h
  letI := h
  exact ambientOriginalEdge_noninvertible a inferInstance

/-- Form a two-edge chain before instantiating the native total category. -/
private def ofEdges {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) : ChangeNerveGroupoid C 2 :=
  ⟨ComposableArrows.mk₂ f g⟩

/-- The long edge reduces to composition in the abstract category. -/
private theorem ofEdges_long {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    changeNerveEdge (ofEdges f g) 0 2 (by decide) = f ≫ g :=
  rfl

/-- The two adjacent edge projections reduce before any native structure is unfolded. -/
private theorem ofEdges_adjacent {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    changeNerveEdge (ofEdges f g) 0 1 (by decide) = f ∧
    changeNerveEdge (ofEdges f g) 1 2 (by decide) = g :=
  ⟨rfl, rfl⟩

/-- The actual two-chain uses distinguishable maps on one sort and collapses another in both steps. -/
def originalChain : ChangeNerveGroupoid OriginalFixed 2 :=
  ofEdges (originalEdge 3) (originalEdge 5)

/-- The long edge is the actual composite in the original specified total. -/
theorem originalChain_long :
    changeNerveEdge originalChain 0 2 (by decide) = originalEdge 3 ≫ originalEdge 5 :=
  ofEdges_long (originalEdge 3) (originalEdge 5)

/-- The two adjacent edges are the original specified state changes. -/
theorem originalChain_adjacent :
    changeNerveEdge originalChain 0 1 (by decide) = originalEdge 3 ∧
    changeNerveEdge originalChain 1 2 (by decide) = originalEdge 5 :=
  ofEdges_adjacent (originalEdge 3) (originalEdge 5)

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
