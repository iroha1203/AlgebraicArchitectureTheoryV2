import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveTheoryMode
import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveDirectRestriction

/-!
# Direct actions on genuine indexed six-equation presentations

A displayed model arrow in an arbitrary theory fiber is determined by its
carrier components. Its coordinates include the isomorphism to the actual
referenced model pullback. This identifies the six written equations with
the indexed carrier image before applying any coefficient or context action.

## Implementation notes

The forward image completes the supplied variables with their common
reference maps. The inverse reads the variable positions. Model occurrence
is used only in the proof of the six equations for the independent values.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j b c u v w t a d k cv cp ch cl cx w' t' a' d' k' cv' cp' ch' cl' cx' m n

noncomputable section

namespace SHIGURE.SemanticChanges.CanonicalPrimitiveIndexedRestriction

open CanonicalPrimitive PrimitiveDirectRestriction PrimitiveIndexedDirectRestriction
open CanonicalPrimitiveDirectRestriction

variable {J : Type j} [Category.{b} J]
variable {P Q : TheoryPresentationData.{u,j,b} J}
variable {F G : TheorySemantics.{j,b,c,max u v} J}
variable {V : TheoryModels.{j,b,u,v,w,t,a,d,k,cv,cp,ch,cl,cx} P}

/-- The carrier image of the actual indexed action uses its original
displayed carrier functors and the natural pullback chart. -/
def chart (E : V.Action F) : Carriers.{j,b,c,u,v,w} V.carrier F where
  SortName i := (P.presentation i).signature.SortType
  read := E.carriers
  faithful i := ⟨fun h => E.carriers_map_injective i h⟩
  sort f := (P.representative f).onSort
  pull := E.pullCarriers

variable (E : V.Action F)

/-- Completing independent variables uses only the named references and
assignments. Membership of the result uses the displayed evaluation theorem. -/
def toImage {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) : Image (chart E) f A B :=
  ⟨(E.interpreted f).reference.components ((E.display i).functor.obj A)
    ((E.display k).functor.obj B) H.val,
    E.primitiveMode.evaluate f A B H, funext (E.component_evaluate f A B H)⟩

/-- A variable in the completed carrier image has exactly its original value. -/
theorem toImage_variable {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) (s : (P.sharedNames i k).VariableSort) :
    (toImage E f A B H).val s.val = H.val s :=
  (E.interpreted f).reference.components_variable _ _ H.val s

/-- The chart calculation for every component of a semantic map, including
the non-strict displayed pullback and both shared endpoint references. -/
theorem toImage_recover {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (g : A ⟶ (theoryRestriction F f).obj B) :
    toImage E f A B (E.primitiveMode.recover f A B g) = (mode (chart E)).recover f A B g := by
  apply Subtype.ext
  funext s
  have h := E.component_evaluate f A B (E.primitiveMode.recover f A B g) s
  rw [E.primitiveMode.evaluate_recover] at h
  exact h.symm

/-- A carrier image satisfies the actual written equations when projected
to its variable names. The occurrence witness proves this property only. -/
def fromImage {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : Image (chart E) f A B) : E.Symbols f A B := by
  refine ⟨fun s => H.val s.val, ?_⟩
  obtain ⟨g, hg⟩ := H.property
  let x := E.primitiveMode.recover f A B g
  have images : toImage E f A B x = H := (toImage_recover E f A B g).trans (Subtype.ext hg)
  have hx : x.val = (fun s : (P.sharedNames i k).VariableSort => H.val s.val) := by
    funext s
    exact (toImage_variable E f A B x s).symm.trans
      (congrArg (fun z : Image (chart E) f A B => z.val s.val) images)
  exact hx ▸ x.property

/-- Genuine six-equation assignments in any displayed theory fiber are
precisely the carrier image of that fiber, including noninvertible states. -/
def sixImageEquiv {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k) :
    E.Symbols f A B ≃ Image (chart E) f A B where
  toFun := toImage E f A B
  invFun := fromImage E f A B
  left_inv H := Subtype.ext (funext (toImage_variable E f A B H))
  right_inv H := by
    obtain ⟨g, hg⟩ := H.property
    let x := E.primitiveMode.recover f A B g
    have images : toImage E f A B x = H := (toImage_recover E f A B g).trans (Subtype.ext hg)
    rw [← images]
    exact congrArg (toImage E f A B) (Subtype.ext (funext (toImage_variable E f A B x)))

/-- Evaluation in the carrier-image groupoid returns exactly the original
model arrow obtained from the written six-equation object. -/
theorem evaluate_toImage {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) :
    (mode (chart E)).evaluate f A B (toImage E f A B H) = E.primitiveMode.evaluate f A B H := by
  apply values_injective (chart E) f
  exact (values_evaluate (chart E) f A B _).trans (funext (E.component_evaluate f A B H)).symm

variable {W : TheoryModels.{j,b,u,v,w',t',a',d',k',cv',cp',ch',cl',cx'} Q} (U : W.Action G) {α : F ⟶ G}

/-- Direct coefficient action on genuine six-equation variables. Its
object formula is the dependent coefficient action on the original maps. -/
def coefficientSymbols (p : Coefficient (chart E) (chart U) α)
    {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) : U.Symbols f ((app α i).obj A) ((app α k).obj B) :=
  fromImage U f _ _ (p.symbols f A B (toImage E f A B H))

/-- Each coefficient-changed variable is the actual changed old component
with the original χ of the indexed model functors. -/
theorem coefficientSymbols_variable (p : Coefficient (chart E) (chart U) α)
    {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) (s : (Q.sharedNames i k).VariableSort) :
    (coefficientSymbols E U p f A B H).val s =
      p.raw f A B (toImage E f A B H).val s.val := rfl

/-- All directly changed variables give the carrier reading of the
coefficient-changed model arrow followed by the actual interchange. -/
theorem coefficientSymbols_eq_transport (p : Coefficient (chart E) (chart U) α)
    {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) :
    coefficientSymbols E U p f A B H = E.primitiveMode.transportSymbols U.primitiveMode α f A B H := by
  apply (sixImageEquiv U f _ _).injective
  change sixImageEquiv U f _ _ ((sixImageEquiv U f _ _).symm _) = toImage U f _ _
    (U.primitiveMode.recover f _ _ _)
  rw [Equiv.apply_symm_apply, toImage_recover, p.symbols_eq_transport]
  change (mode (chart U)).recover f _ _ ((app α i).map
    ((mode (chart E)).evaluate f A B (toImage E f A B H)) ≫ _) = _
  rw [evaluate_toImage]

/-- The direct coefficient action on the whole genuine comparison
groupoid preserves both endpoints of every theory-changing comparison. -/
def coefficientFunctor (p : Coefficient (chart E) (chart U) α) :
    E.primitiveMode.Comparisons ⥤ U.primitiveMode.Comparisons :=
  withSymbols α (coefficientSymbols E U p) (coefficientSymbols_eq_transport E U p)

/-- The direct coefficient functor agrees on objects and on all
comparison morphisms with the original strong model transformation. -/
theorem coefficientFunctor_eq (p : Coefficient (chart E) (chart U) α) :
    coefficientFunctor E U p = E.primitiveMode.transport U.primitiveMode α := copied_eq _ _ _

/-- Evaluation commutes with direct coefficient action naturally on the
genuine indexed presentation. -/
def coefficientReadout (p : Coefficient (chart E) (chart U) α) :
    coefficientFunctor E U p ⋙ U.primitiveMode.readout ≅ E.primitiveMode.readout ⋙
      mapChanges (Pseudofunctor.CoGrothendieck.map α) :=
  eqToIso (congrArg (· ⋙ U.primitiveMode.readout) (coefficientFunctor_eq E U p)) ≪≫
    E.primitiveMode.transportReadout U.primitiveMode α

section NamedContexts

variable {C : Cat.{v,w}}

/-- The fiber of `TheoryModels` over a specified carrier category. A
declaration restriction retains this category while changing the actual
signature, model functors, fixed vocabulary and reference. -/
structure ModelsAt (C : Cat.{v,w}) (P : TheoryPresentationData.{u,j,b} J) where
  /-- The fixed endpoint models. -/
  fixedModels : Type k
  /-- The mode's fixed primitive rule in the specified carrier category. -/
  fixedRule : StructureRule.{u,v,w,k,a,d} P.fixedSignature C fixedModels
  /-- The shared reference of the specified presentation. -/
  reference : fixedRule.Category
  /-- Admitted objects of each independent endpoint presentation. -/
  models : J → Type t
  /-- The actual model rule at an endpoint. -/
  rule (i : J) : StructureRule.{u,v,w,t,a,d} (P.presentation i).signature C (models i)
  /-- The original constructor operations shared by incoming arrows at this model. -/
  operations (i : J) (B : models i) : OriginalProgram.Algebra.{u,v,w,t,a,d,cv,cp,ch,cl,cx} (rule i) B
  /-- Shared input comparisons for the named fixed vocabulary of each endpoint. -/
  inputs (i : J) : SupportedInputComparison fixedRule (rule i) (P.fixedNames i).val.onSort
  /-- The profile correspondence of the two rules at the fixed sort map and model. -/
  sourceContexts (i k : J) (σ : (P.presentation i).signature.SortType → (P.presentation k).signature.SortType)
      (B : models k) : SelectedOriginal.Contexts σ B
        ((inputs k).sameFrame.trans (inputs i).sameFrame.symm) (operations k B)
  /-- The whole named shared reduct of the actual endpoint. -/
  reduct (i : J) : NamedPrimitiveReduct.Realization (rule i) fixedRule (P.fixedNames i).val (inputs i)

/-- Read an ambient-indexed presentation as the original theory model family. -/
def ModelsAt.pack (A : ModelsAt C P) : TheoryModels P :=
  ⟨C, A.fixedModels, A.fixedRule, A.reference, A.models, A.rule, A.operations, A.inputs, A.sourceContexts, A.reduct⟩

/-- Every original family has the indicated ambient-indexed presentation. -/
def ModelsAt.ofTheoryModels (V : TheoryModels P) : ModelsAt V.carrier P :=
  ⟨V.fixedModels, V.fixedRule, V.reference, V.models, V.rule, V.operations, V.inputs, V.sourceContexts, V.reduct⟩

/-- Returning a model family from its ambient fiber preserves all its
original data and model functors. -/
theorem ModelsAt.pack_ofTheoryModels (V : TheoryModels P) : (ModelsAt.ofTheoryModels V).pack = V := rfl

variable {A : ModelsAt.{j,b,u,v,w,t,a,d,k,cv,cp,ch,cl,cx} C P}
variable {B : ModelsAt.{j,b,u,v,w,t',a,d,k',cv',cp',ch',cl',cx'} C Q}

/-- Model-level declaration restriction between two genuine presentations
in their common ambient category. All retained model functors must realize
the original named primitive projections. -/
structure NamedRestriction (A : ModelsAt.{j,b,u,v,w,t,a,d,k,cv,cp,ch,cl,cx} C P)
    (B : ModelsAt.{j,b,u,v,w,t',a,d,k',cv',cp',ch',cl',cx'} C Q) where
  /-- The retained fixed vocabulary. -/
  fixed : Subsignature Q.fixedSignature P.fixedSignature
  /-- The supported input comparison along its actual inclusion. -/
  fixedInputs : SupportedInputComparison B.fixedRule A.fixedRule fixed.val.onSort
  /-- The actual reduct on the shared model vocabulary. -/
  fixedReduct : NamedPrimitiveReduct.Realization A.fixedRule B.fixedRule fixed.val fixedInputs
  /-- The retained reference carries its specified coordinates. -/
  reference : fixedReduct.reduct.obj A.reference ≅ B.reference
  /-- The actual included primitive names in every theory. -/
  names (i : J) : Subsignature (Q.presentation i).signature (P.presentation i).signature
  /-- Variable names remain variable under inclusion, as for supported pairs. -/
  fixed_range (i : J) (s : (Q.presentation i).signature.SortType) :
    (names i).val.onSort s ∈ Set.range (P.fixedNames i).val.onSort ↔
      s ∈ Set.range (Q.fixedNames i).val.onSort
  /-- The selected representatives commute on their retained sort names. -/
  sort_comm {i k : J} (f : i ⟶ k) (s : (Q.presentation i).signature.SortType) :
    (names k).val.onSort ((Q.representative f).onSort s) =
      (P.representative f).onSort ((names i).val.onSort s)
  /-- Supported inputs of the actual retained declarations in each theory. -/
  input (i : J) : SupportedInputComparison (B.rule i) (A.rule i) (names i).val.onSort
  /-- Each endpoint functor reads the retained original primitive structure. -/
  endpoint (i : J) : NamedPrimitiveReduct.Realization (A.rule i) (B.rule i) (names i).val (input i)
  /-- Restricting models before or after their fixed reduct gives the given
  comparison of whole primitive structures. -/
  shared (i : J) :
    (endpoint i).reduct ⋙ (B.reduct i).reduct ≅ (A.reduct i).reduct ⋙ fixedReduct.reduct

namespace NamedRestriction

variable (N : NamedRestriction A B)

/-- The model functor on the two referenced categories follows from the
commuting actual primitive reducts. -/
def models (i : J) : A.pack.Models i ⥤ B.pack.Models i :=
  referencedRestriction (N.endpoint i).reduct N.fixedReduct.reduct N.reference (N.shared i)

/-- The literal carrier coordinates of the underlying named-model reduct. -/
def retains (i : J) : Retains
    (ReferencedPrimitiveModel.forget (A.reduct i).reduct A.reference ⋙ ruleCarriers (A.rule i))
    (ReferencedPrimitiveModel.forget (B.reduct i).reduct B.reference ⋙ ruleCarriers (B.rule i))
    (N.models i) (N.names i).val.onSort :=
  namedRetains (N.endpoint i) N.fixedReduct.reduct N.reference (N.shared i)

/-- The retained variable identifier in the larger primitive comparison. -/
def variableName {i k : J} (s : (Q.sharedNames i k).VariableSort) :
    (P.sharedNames i k).VariableSort :=
  ⟨(N.names i).val.onSort s.val, fun h => s.property ((N.fixed_range i s.val).mp h)⟩

variable {N}
variable {E : A.pack.Action F} {U : B.pack.Action G} {α : F ⟶ G}

/-- The chart of the actual semantic context functor consists of
isomorphisms of referenced model functors. Its components may be nonidentity. -/
abbrev Displays (N : NamedRestriction A B) (E : A.pack.Action F) (U : B.pack.Action G)
    (α : F ⟶ G) :=
  ∀ i : J, app α i ⋙ (U.display i).functor ≅ (E.display i).functor ⋙ N.models i

/-- Read the model chart and follow it by the literal equality coordinates
of the named reduction. This determines both outer coordinates independently
of the comparison family. -/
def coordinates (p : N.Displays E U α) (i : J) :
    app α i ⋙ U.carriers i ≅ E.carriers i ⋙ select C (N.names i).val.onSort :=
  Functor.isoWhiskerRight (p i)
    (ReferencedPrimitiveModel.forget (B.reduct i).reduct B.reference ⋙ ruleCarriers (B.rule i)) ≪≫
    Functor.isoWhiskerLeft (E.display i).functor (N.retains i).coordinates

/-- A commuting sort square induces the target carrier identification at
the selected representative, independently of all model morphisms. -/
private def renameTarget {K : Type*} [Category* K] {Y : Type*} [Category* Y]
    {I I' T T' : Type*} (X : K ⥤ (T → Y)) (e : I' → I) (n : T' → T)
    (σ : I → T) (τ : I' → T') (h : ∀ s, n (τ s) = σ (e s)) :
    (X ⋙ select Y n) ⋙ select Y τ ≅ (X ⋙ select Y σ) ⋙ select Y e :=
  NatIso.pi' fun s => eqToIso
    (congrArg (fun t : T => X ⋙ Pi.eval (fun _ : T => Y) t) (h s))

/-- Target chart at the translated retained positions. -/
def targetCoordinates (p : N.Displays E U α) {i k : J} (f : i ⟶ k) :
    app α k ⋙ (U.carriers k ⋙ select C (Q.representative f).onSort) ≅
      (E.carriers k ⋙ select C (P.representative f).onSort) ⋙ select C (N.names i).val.onSort :=
  Functor.isoWhiskerRight (coordinates p k) (select C (Q.representative f).onSort) ≪≫
    renameTarget (E.carriers k) _ _ _ _ (N.sort_comm f)

/-- Compatibility of the actual model-level restriction/pullback
interchange with the two charts. Its sole object argument is a target
model; no comparison symbol occurs in its specification. -/
def CompatibleCharts (p : N.Displays E U α) : Prop :=
  ∀ {i k : J} (f : i ⟶ k) (Y : theoryFiber F k),
    (U.carriers i).map ((interchange α f).hom.app Y) ≫ (U.pullCarriers f).hom.app ((app α k).obj Y) =
      (coordinates p i).hom.app ((theoryRestriction F f).obj Y) ≫
        (select C (N.names i).val.onSort).map ((E.pullCarriers f).hom.app Y) ≫
        (targetCoordinates p f).inv.app Y

/-- Project the actual reference completion at the retained sort and
conjugate by the two model charts. This formula never evaluates a state map. -/
def raw (p : N.Displays E U α) {i k : J} (f : i ⟶ k) (X : theoryFiber F i) (Y : theoryFiber F k)
    (H : Family (chart E) f X Y) : Family (chart U) f ((app α i).obj X) ((app α k).obj Y) :=
  (coordinates p i).hom.app X ≫ (select C (N.names i).val.onSort).map H ≫
    (targetCoordinates p f).inv.app Y

/-- Restricting the actual model map computes precisely the direct
formula with its full displayed coordinate change. -/
theorem raw_values (p : N.Displays E U α) (law : CompatibleCharts p)
    {i k : J} (f : i ⟶ k) (X : theoryFiber F i) (Y : theoryFiber F k)
    (g : X ⟶ (theoryRestriction F f).obj Y) :
    raw p f X Y (values (chart E) f g) =
      values (chart U) f ((app α i).map g ≫ (interchange α f).hom.app Y) := by
  have n := (coordinates p i).hom.naturality g
  change (U.carriers i).map ((app α i).map g) ≫ (coordinates p i).hom.app _ =
    (coordinates p i).hom.app X ≫ (select C (N.names i).val.onSort).map ((E.carriers i).map g) at n
  symm
  change (U.carriers i).map ((app α i).map g ≫ (interchange α f).hom.app Y) ≫
    (U.pullCarriers f).hom.app ((app α k).obj Y) = (coordinates p i).hom.app X ≫
    (select C (N.names i).val.onSort).map ((E.carriers i).map g ≫ (E.pullCarriers f).hom.app Y) ≫
    (targetCoordinates p f).inv.app Y
  rw [Functor.map_comp, Category.assoc, law f Y, ← Category.assoc, n]
  simp only [Category.assoc, Functor.map_comp]

/-- The directly restricted independent variables obey the smaller
presentation's genuine six equations through occurrence of the restricted model map. -/
def symbols (p : N.Displays E U α) (law : CompatibleCharts p)
    {i k : J} (f : i ⟶ k) (X : theoryFiber F i) (Y : theoryFiber F k)
    (H : E.Symbols f X Y) : U.Symbols f ((app α i).obj X) ((app α k).obj Y) :=
  fromImage U f _ _ ⟨raw p f X Y (toImage E f X Y H).val, by
    obtain ⟨g, hg⟩ := (toImage E f X Y H).property
    exact ⟨_, (raw_values p law f X Y g).symm.trans (congrArg (raw p f X Y) hg)⟩⟩

/-- A retained variable reads exactly its original written variable,
between the independently calculated source and target coordinates. -/
theorem symbols_variable (p : N.Displays E U α) (law : CompatibleCharts p)
    {i k : J} (f : i ⟶ k) (X : theoryFiber F i) (Y : theoryFiber F k)
    (H : E.Symbols f X Y) (s : (Q.sharedNames i k).VariableSort) :
    (symbols p law f X Y H).val s =
      (coordinates p i).hom.app X s.val ≫ H.val (N.variableName s) ≫
        (targetCoordinates p f).inv.app Y s.val := by
  change _ ≫ (toImage E f X Y H).val (N.variableName s).val ≫ _ = _
  rw [toImage_variable]

/-- The direct action and the actual semantic action agree on the
original six-equation symbols at every theory arrow. -/
theorem symbols_eq_transport (p : N.Displays E U α) (law : CompatibleCharts p)
    {i k : J} (f : i ⟶ k) (X : theoryFiber F i) (Y : theoryFiber F k)
    (H : E.Symbols f X Y) :
    symbols p law f X Y H = E.primitiveMode.transportSymbols U.primitiveMode α f X Y H := by
  apply (sixImageEquiv U f _ _).injective
  change sixImageEquiv U f _ _ ((sixImageEquiv U f _ _).symm _) = toImage U f _ _
    (U.primitiveMode.recover f _ _ _)
  rw [Equiv.apply_symm_apply, toImage_recover]
  apply Subtype.ext
  change raw p f X Y (toImage E f X Y H).val = values (chart U) f _
  have occ : values (chart E) f (E.primitiveMode.evaluate f X Y H) = (toImage E f X Y H).val :=
    funext (E.component_evaluate f X Y H)
  rw [← occ, raw_values p law]
  rfl

/-- The genuine context functor on all theory-changing comparisons,
with objects given by direct restriction of the written variables. -/
def functor (p : N.Displays E U α) (law : CompatibleCharts p) :
    E.primitiveMode.Comparisons ⥤ U.primitiveMode.Comparisons :=
  withSymbols α (symbols p law) (symbols_eq_transport p law)

/-- Comparison maps agree with the complete strong model action at both endpoints. -/
theorem functor_eq (p : N.Displays E U α) (law : CompatibleCharts p) :
    functor p law = E.primitiveMode.transport U.primitiveMode α := copied_eq _ _ _

/-- The readout of the direct named action is pseudonatural on moving
theories and their comparison isomorphisms. -/
def readout (p : N.Displays E U α) (law : CompatibleCharts p) :
    functor p law ⋙ U.primitiveMode.readout ≅ E.primitiveMode.readout ⋙
      mapChanges (Pseudofunctor.CoGrothendieck.map α) :=
  eqToIso (congrArg (· ⋙ U.primitiveMode.readout) (functor_eq p law)) ≪≫
    E.primitiveMode.transportReadout U.primitiveMode α

end NamedRestriction

end NamedContexts

section Coherence

variable {Z : Type m} [Category.{n} Z] (L : CoefficientTheoryFamily.{m,j,n,b,max u v,c} Z J)
variable {T : Z → TheoryPresentationData.{u,j,b} J}
variable {C : Cat.{v,w}} {A : ∀ z, ModelsAt.{j,b,u,v,w,t,a,d,k,cv,cp,ch,cl,cx} C (T z)}
variable (E : ∀ z, (A z).pack.Action (L.obj (.mk z)))

/-- Direct naming and coordinate change use the unit of the actual model
family at every comparison, through the genuine six-equation equivalence. -/
def contextUnit (z : Z) {N : NamedRestriction (A z) (A z)}
    (p : N.Displays (E z) (E z) (L.map (𝟙 z).toLoc)) (h : NamedRestriction.CompatibleCharts p) :
    NamedRestriction.functor p h ≅ 𝟭 (E z).primitiveMode.Comparisons :=
  eqToIso (NamedRestriction.functor_eq p h) ≪≫ L.primitiveUnit (fun z => (E z).primitiveMode) z

/-- Two named restrictions compose with the compositor of the same
model family as their displayed coordinate isomorphisms. -/
def contextComposition {x y z : Z} (f : x ⟶ y) (g : y ⟶ z)
    {N : NamedRestriction (A x) (A y)} {M : NamedRestriction (A y) (A z)}
    {K : NamedRestriction (A x) (A z)}
    (p : N.Displays (E x) (E y) (L.map f.toLoc)) (h : NamedRestriction.CompatibleCharts p)
    (q : M.Displays (E y) (E z) (L.map g.toLoc)) (i : NamedRestriction.CompatibleCharts q)
    (r : K.Displays (E x) (E z) (L.map (f ≫ g).toLoc)) (j : NamedRestriction.CompatibleCharts r) :
    NamedRestriction.functor r j ≅ NamedRestriction.functor p h ⋙ NamedRestriction.functor q i :=
  eqToIso (NamedRestriction.functor_eq r j) ≪≫ L.primitiveComposition (fun z => (E z).primitiveMode) f g ≪≫
    eqToIso (congrArg₂ (fun P Q => P ⋙ Q) (NamedRestriction.functor_eq p h).symm
      (NamedRestriction.functor_eq q i).symm)

variable {V : ∀ z, TheoryModels.{j,b,u,v,w,t,a,d,k,cv,cp,ch,cl,cx} (T z)}
variable (R : ∀ z, (V z).Action (L.obj (.mk z)))

/-- The genuine direct coefficient functor at an identity arrow carries
the actual model unit modification. -/
def coefficientUnit (z : Z) (p : Coefficient (chart (R z)) (chart (R z)) (L.map (𝟙 z).toLoc)) :
    coefficientFunctor (R z) (R z) p ≅ 𝟭 (R z).primitiveMode.Comparisons :=
  eqToIso (coefficientFunctor_eq _ _ p) ≪≫ L.primitiveUnit (fun z => (R z).primitiveMode) z

/-- Composing two direct coefficient actions gives the compositor on
the original endpoint models, including every indexed comparison. -/
def coefficientComposition {x y z : Z} (f : x ⟶ y) (g : y ⟶ z)
    (p : Coefficient (chart (R x)) (chart (R y)) (L.map f.toLoc))
    (q : Coefficient (chart (R y)) (chart (R z)) (L.map g.toLoc))
    (r : Coefficient (chart (R x)) (chart (R z)) (L.map (f ≫ g).toLoc)) :
    coefficientFunctor (R x) (R z) r ≅ coefficientFunctor (R x) (R y) p ⋙ coefficientFunctor (R y) (R z) q :=
  eqToIso (coefficientFunctor_eq _ _ r) ≪≫ L.primitiveComposition (fun z => (R z).primitiveMode) f g ≪≫
    eqToIso (congrArg₂ (fun P Q => P ⋙ Q) (coefficientFunctor_eq _ _ p).symm
      (coefficientFunctor_eq _ _ q).symm)

end Coherence

section Interchange

variable {F₀ F₁ F₂ F₃ : TheorySemantics.{j,b,c,max u v} J} {C : Cat.{v,w}} {C' : Cat.{v,w'}}
variable {A : ModelsAt.{j,b,u,v,w,t,a,d,k,cv,cp,ch,cl,cx} C P}
variable {B : ModelsAt.{j,b,u,v,w,t,a,d,k,cv,cp,ch,cl,cx} C Q}
variable {A' : ModelsAt.{j,b,u,v,w',t',a',d',k',cv',cp',ch',cl',cx'} C' P}
variable {B' : ModelsAt.{j,b,u,v,w',t',a',d',k',cv',cp',ch',cl',cx'} C' Q}
variable {E : A.pack.Action F₀} {U : B.pack.Action F₁}
variable {E' : A'.pack.Action F₂} {U' : B'.pack.Action F₃}

/-- The two actions on the original six equations commute by the actual
model interchange modification. This gives naturality for every comparison
between noninvertible state changes, including changes of theory. -/
def coefficientInterchange {a : F₀ ⟶ F₁} {b : F₁ ⟶ F₃} {c : F₀ ⟶ F₂} {d : F₂ ⟶ F₃}
    {N : NamedRestriction A B} {N' : NamedRestriction A' B'}
    (p : N.Displays E U a) (h : NamedRestriction.CompatibleCharts p)
    (q : N'.Displays E' U' d) (h' : NamedRestriction.CompatibleCharts q)
    (small : Coefficient (chart U) (chart U') b) (large : Coefficient (chart E) (chart E') c)
    (χ : a ≫ b ≅ c ≫ d) :
    NamedRestriction.functor p h ⋙ coefficientFunctor U U' small ≅
      coefficientFunctor E E' large ⋙ NamedRestriction.functor q h' :=
  eqToIso (congrArg₂ (fun P Q => P ⋙ Q) (NamedRestriction.functor_eq p h) (coefficientFunctor_eq _ _ small)) ≪≫
    join E.primitiveMode U.primitiveMode U'.primitiveMode a b ≪≫
    Functor.isoWhiskerLeft E.primitiveMode.readout
      (Functor.isoWhiskerRight (mapChangesIso (CoefficientTheoryFamily.totalModification χ)) U'.primitiveMode.inverse) ≪≫
    (join E.primitiveMode E'.primitiveMode U'.primitiveMode c d).symm ≪≫
    eqToIso (congrArg₂ (fun P Q => P ⋙ Q) (coefficientFunctor_eq _ _ large).symm
      (NamedRestriction.functor_eq q h').symm)

end Interchange
end SHIGURE.SemanticChanges.CanonicalPrimitiveIndexedRestriction
