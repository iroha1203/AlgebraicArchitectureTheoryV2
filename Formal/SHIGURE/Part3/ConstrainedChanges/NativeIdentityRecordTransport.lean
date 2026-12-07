import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientRecordTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveOutputRuleFamily
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeAdmissibleRuleFamily
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Actual primitive lifts in the fixed native theory mode

The independent test is the original graph, relation and domain preservation
predicate, before Law tests. On lawful endpoints the Part I construction gives
the same state map as a genuine model map. Identity pullback equality removes
only the presentation of the target; it supplies no additional preservation
certificate. Decorations and all of their original comparisons are retained.
-/

universe u j hj
noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeIdentityRecords

open CategoryTheory SHIGURE.SemanticChanges PrimitiveRecords PrimitiveCoefficientReadout

variable (T : Theory.{u})

/-- The actual native display retains each sorted carrier and each primitive structure map. -/
abbrev display := NativeRuleRecords.carrier T.signature

/-- Raw decorations vary over all carrier squares, before either endpoint passes its Laws. -/
abbrev Decorations := PrimitiveRecords.Decorations.{_,_,_,_,_,_,j,hj} (display T) (display T)

variable (J : Decorations.{u,j,hj} T)

/-- The original raw carrier state is read along the actual identity interpretation. -/
def rawChange (x : PrimitiveRecords.Raw J) : RawNativeChange (Interpretation.identity T) where
  X := (left J).obj x
  Y := (right J).obj x
  f := state J x

/-- Primitive preservation remains a test of the independently given raw functions and structures. -/
def preserves (x : PrimitiveRecords.Raw J) : Prop := (rawChange T J x).rawPrimitivePreserves

/-- The actual primitive tests construct the required lift, retaining every original carrier value. -/
def pointwiseLift :
    PointwiseLift (𝟭 (Structure T.signature)) (𝟭 (Structure T.signature))
      (display T) J T.modelProperty (preserves T J) := by
  intro x hx hy hp
  let X : Model T := ⟨(left J).obj x, hx⟩
  let Y : Model T := ⟨(right J).obj x, hy⟩
  let primitive : X ⟶ (Interpretation.identity T).pullback.obj Y :=
    (rawChange T J x).actualModelHom hx hy hp
  have target : (Interpretation.identity T).pullback.obj Y = Y :=
    congrArg (fun F : Model T ⥤ Model T => F.obj Y) (Interpretation.pullback_identity T)
  let actual : X ⟶ Y := primitive ≫ eqToHom target
  refine ⟨actual.hom, ?_⟩
  funext s a
  change actual.hom.onSort s a = state J x s a
  simp only [actual, Model.comp_apply, Model.eqToHom_apply, cast_eq]
  rfl

variable (extra : PrimitiveRecords.Raw J → Prop)

/-- The full independent record predicate includes the original two Law tests and primitive equations. -/
abbrev tests := PrimitiveCoefficientReadout.tests
  (𝟭 (Structure T.signature)) (𝟭 (Structure T.signature))
  (display T) J T.modelProperty (preserves T J) extra

/-- Admitted fixed-theory records retain every decoration comparison from the original raw groupoid. -/
abbrev Admitted := PrimitiveRecords.Adm (tests T J extra)

/-- The fixed-theory actual change functor is generated from the raw primitive state and the proved lift. -/
def readout : Admitted T J extra ⥤ ChangeGroupoid (Model T) :=
  PrimitiveCoefficientReadout.changes (𝟭 _) (𝟭 _) (display T) J T.modelProperty
    (preserves T J) extra (pointwiseLift T J)

/-- Reading the actual semantic arrow returns the same sorted function recorded before the Law tests. -/
theorem readout_state (x : Admitted T J extra) (s : T.signature.SortType)
    (a : ((left J).obj x.obj).carrier s) :
    ((readout T J extra).obj x).of.hom.hom.onSort s a = state J x.obj s a := by
  have displayed := PrimitiveCoefficientReadout.changes_state
    (𝟭 (Structure T.signature)) (𝟭 (Structure T.signature)) (display T) J T.modelProperty
      (preserves T J) extra (pointwiseLift T J) x
  exact congrFun (congrFun displayed s) a

section ConstantNativeAction

universe b hb g d hd
variable {B : Type b} [Category.{hb} B]

/-- Native set semantics transports the original raw structure identically over its coefficient index. -/
def structureFamily : Pseudofunctor (LocallyDiscrete B) Cat.{u,u+1} :=
  ((Functor.const B).obj (Cat.of (Structure T.signature))).toPseudoFunctor'

/-- The same coefficient action retains the entire original family of sorted carriers. -/
def carrierFamily : Pseudofunctor (LocallyDiscrete B) Cat.{u,u+1} :=
  ((Functor.const B).obj (Cat.of (T.signature.SortType → Type u))).toPseudoFunctor'

/-- The actual carrier functor compares these two native coefficient actions. -/
def displayFamily : FamilyComparison (structureFamily T (B := B)) (carrierFamily T (B := B)) where
  app _ := display T
  naturality _ := Iso.refl _
  unit := by
    intro a x
    change 𝟙 _ ≫ 𝟙 _ = (display T).map (𝟙 x)
    simp
  composition := by
    intro a b c f g x
    change 𝟙 _ ≫ 𝟙 _ = (display T).map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- The actual written Laws remain the independent model predicate in every native coefficient fiber. -/
def lawFamily : (structureFamily T (B := B)).ObjectProperty where
  prop _ := T.modelProperty

/-- Identity native coefficient action preserves the same written Law proof, without replacing it by truth. -/
instance lawFamilyClosed : (lawFamily T (B := B)).IsClosedUnderMapObj where
  map_obj h _ := h

variable {G : RuleShape.{g}} (R : RuleData.{g,d} G)
  [Groupoid.{hd} (R.Data G.outputType)]

/-- The native set coefficient action is constructed on every untested record, including ungenerated records. -/
def constantRawAction : RawRuleRecordTransport (fun _ : B => R) where
  map _ := 𝟭 _
  unit _ := Iso.refl _
  comp _ _ := Iso.refl _
  left_triangle _ x := by change 𝟙 x ≫ 𝟙 x = 𝟙 x; exact Category.id_comp _
  right_triangle _ x := by change 𝟙 x ≫ 𝟙 x = 𝟙 x; exact Category.id_comp _
  pentagon _ _ _ x := by change 𝟙 x ≫ 𝟙 x = 𝟙 x ≫ 𝟙 x ≫ 𝟙 x; simp

/-- Every independently specified admissibility test is preserved by this actual identity action. -/
def constantAdmissibleAction (Q : AdmissibleData R) :
    RuleRecordTransport (fun _ : B => Q) where
  map := (constantRawAction (B := B) R).map
  preserves _ _ h := h
  unit := (constantRawAction (B := B) R).unit
  comp := (constantRawAction (B := B) R).comp
  left_triangle := (constantRawAction (B := B) R).left_triangle
  right_triangle := (constantRawAction (B := B) R).right_triangle
  pentagon := (constantRawAction (B := B) R).pentagon

open PrimitiveCoefficientDiagrams

/-- Identity native reindexing retains the left component of every abstract raw comparison. -/
private theorem reindex_map_left {a b : B} (f : a ⟶ b)
    {x y : RawDiagram (display T)} (h : x ⟶ y) :
    ((diagramReindex (structureFamily T) (carrierFamily T) (displayFamily T) f).map h).iso.hom.left =
      h.iso.hom.left :=
  rawDiagramMap_map_left ((structureFamily T).map f.toLoc).toFunctor
    ((carrierFamily T).map f.toLoc).toFunctor ((displayFamily T).naturality f) h

/-- Identity native reindexing retains the right component of the same original raw comparison. -/
private theorem reindex_map_right {a b : B} (f : a ⟶ b)
    {x y : RawDiagram (display T)} (h : x ⟶ y) :
    ((diagramReindex (structureFamily T) (carrierFamily T) (displayFamily T) f).map h).iso.hom.right =
      h.iso.hom.right :=
  rawDiagramMap_map_right ((structureFamily T).map f.toLoc).toFunctor
    ((carrierFamily T).map f.toLoc).toFunctor ((displayFamily T).naturality f) h

variable (diagram : R.Data G.outputType ⥤ RawDiagram (display T))

/-- The original raw native diagram has its identity endpoint comparison to its actual coefficient image. -/
def constantDiagramComparison {a b : B} (f : a ⟶ b) (x : R.Data G.outputType) :
    diagram.obj (((constantRawAction (B := B) R).map f).obj x) ≅
      (diagramReindex (structureFamily T) (carrierFamily T) (displayFamily T) f).obj (diagram.obj x) :=
  Core.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    change (display T).map (𝟙 _) ≫ (𝟙 _ ≫ (diagram.obj x).of.hom ≫ 𝟙 _) =
      (diagram.obj x).of.hom ≫ (display T).map (𝟙 _)
    simp))

/-- Naturality and both coherence laws are generated on the actual raw diagrams before restricting any Law or preservation test. -/
def constantDiagramTransport :
    RawDiagramTransport (structureFamily T (B := B)) (carrierFamily T (B := B)) (displayFamily T)
      (constantRawAction (B := B) R) (fun _ => diagram) where
  comparison := constantDiagramComparison T R diagram
  naturality := by
    intro a b f x y g
    apply Core.hom_ext
    apply Comma.hom_ext
    · change (diagram.map g).iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫
        ((diagramReindex (structureFamily T) (carrierFamily T) (displayFamily T) f).map
          (diagram.map g)).iso.hom.left
      rw [Category.comp_id, Category.id_comp, reindex_map_left]
    · change (diagram.map g).iso.hom.right ≫ 𝟙 _ = 𝟙 _ ≫
        ((diagramReindex (structureFamily T) (carrierFamily T) (displayFamily T) f).map
          (diagram.map g)).iso.hom.right
      rw [Category.comp_id, Category.id_comp, reindex_map_right]
  unit := by
    intro a x
    apply Core.hom_ext
    apply Comma.hom_ext
    · change 𝟙 _ ≫ 𝟙 _ = (diagram.map (𝟙 x)).iso.hom.left
      rw [diagram.map_id]
      exact Category.id_comp _
    · change 𝟙 _ ≫ 𝟙 _ = (diagram.map (𝟙 x)).iso.hom.right
      rw [diagram.map_id]
      exact Category.id_comp _
  composition := by
    intro a b c f g x
    apply Core.hom_ext
    apply Comma.hom_ext
    · change 𝟙 _ ≫ 𝟙 _ = (diagram.map (𝟙 x)).iso.hom.left ≫ 𝟙 _ ≫
        ((diagramReindex (structureFamily T) (carrierFamily T) (displayFamily T) g).map
          (constantDiagramComparison T R diagram f x).hom).iso.hom.left
      rw [reindex_map_left, diagram.map_id]
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp only [Category.id_comp]
    · change 𝟙 _ ≫ 𝟙 _ = (diagram.map (𝟙 x)).iso.hom.right ≫ 𝟙 _ ≫
        ((diagramReindex (structureFamily T) (carrierFamily T) (displayFamily T) g).map
          (constantDiagramComparison T R diagram f x).hom).iso.hom.right
      rw [reindex_map_right, diagram.map_id]
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp only [Category.id_comp]

/-- The actual native raw diagram projects exactly the two primitive structures and their original carrier map. -/
def nativeDiagram : PrimitiveRecords.Raw J ⥤ RawDiagram (display T) :=
  PrimitiveCoefficientReadout.rawDiagram (𝟭 _) (𝟭 _) (display T) J

variable {Shape : PrimitiveOutputRules.Shape.{g}}
  {aux : Shape.Aux → Type (max (u + 1) j)}
  (O : PrimitiveOutputRules.Operations Shape (PrimitiveRecords.Raw J) aux)

/-- Generate the constant coefficient action on all raw outputs of the actual native rule family. -/
def nativeRawAction : RawRuleRecordTransport (fun _ : B => O.rules) :=
  constantRawAction (B := B) O.rules

/-- Generate the raw diagram comparison of that same actual native rule family. -/
def nativeRawDiagramTransport :
    RawDiagramTransport (structureFamily T (B := B)) (carrierFamily T (B := B)) (displayFamily T)
      (nativeRawAction (B := B) T J O)
        (fun _ : B => (nativeDiagram T J : PrimitiveRecords.Raw J ⥤ RawDiagram (display T))) :=
  constantDiagramTransport T O.rules (nativeDiagram T J)

/-- The actual two Law tests, primitive preservation, and independently supplied auxiliary conditions are closed under native coefficient transport. -/
def nativeAdmissibleAction (auxGood : ∀ i, Set (aux i)) :
    RuleRecordTransport (fun _ : B =>
      O.predicates (PrimitiveRecords.Q (tests T J extra)) auxGood) :=
  constantAdmissibleAction (B := B) O.rules
    (O.predicates (PrimitiveRecords.Q (tests T J extra)) auxGood)

end ConstantNativeAction

end SHIGURE.ConstrainedChanges.NativeIdentityRecords
