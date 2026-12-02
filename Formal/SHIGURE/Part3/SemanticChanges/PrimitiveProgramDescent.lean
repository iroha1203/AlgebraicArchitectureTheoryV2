import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicPrimitivePrograms

/-!
# Descending individual translated primitives from the ordered input

The source and target may present different quotients of the ordered
word, even at a used profile. A total value descends when its composite
from the word factors through the source presentation. Predicates can
be pulled back along a compatible input map or descended through their
own displayed word domain. All existence data refer to the individual
translated declarations of the selected interpretation at an actual
target model, before choosing a source endpoint or comparison map.
-/

open CategoryTheory

universe u v w t₀ t₁ h d hp dp k

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

namespace WordDescent

variable {C : Type*} [Category* C] {W X Y V : C}

/-- A translated total value, descended on its own actual input. -/
structure Value (a : W ⟶ X) (b : W ⟶ Y) (v : Y ⟶ V) where
  value : X ⟶ V
  factors : a ≫ value = b ≫ v

/-- The ordered presentation determines the descended value uniquely. -/
theorem Value.unique {a : W ⟶ X} [Epi a] {b : W ⟶ Y} {v : Y ⟶ V}
    (p q : Value a b v) : p.value = q.value :=
  (cancel_epi a).mp (p.factors.trans q.factors.symm)

/-- The actual inverse image along an input map compatible with the ordered
positions. The lift to the specified target domain is unique by monicity. -/
structure Along (a : W ⟶ X) (b : W ⟶ Y) (q : MonoOver Y) where
  input : X ⟶ Y
  ordered : a ≫ input = b
  predicate : MonoOver X
  lift : predicate.obj.left ⟶ q.obj.left
  over : lift ≫ q.arrow = predicate.arrow ≫ input
  inverseImage : ActualPrimitivePredicate.InverseImage input q predicate

/-- Descend a predicate from its word domain without an input comparison
map. The word reads exactly the same predicate on either presentation.
The source mono is the least mono containing all its admitted word lifts. -/
structure FromWord (a : W ⟶ X) (b : W ⟶ Y) (q : MonoOver Y) where
  word : MonoOver W
  predicate : MonoOver X
  sourceLift : word.obj.left ⟶ predicate.obj.left
  targetLift : word.obj.left ⟶ q.obj.left
  source_square : sourceLift ≫ predicate.arrow = word.arrow ≫ a
  target_square : targetLift ≫ q.arrow = word.arrow ≫ b
  source_preimage : ActualPrimitivePredicate.InverseImage a predicate word
  target_preimage : ActualPrimitivePredicate.InverseImage b q word
  image : ∀ m : MonoOver X, ActualPrimitivePredicate.Below predicate m ↔
    ActualPrimitivePredicate.Factors (word.arrow ≫ a) m

/-- Three realizations of a selected predicate. An isomorphic presentation
retains its actual domain object, independently of the behavior of other
monos under the quotient from the word. -/
inductive Predicate (a : W ⟶ X) (b : W ⟶ Y) (q : MonoOver Y)
  | identified (e : X ≅ Y) (ordered : a ≫ e.hom = b)
  | along (data : Along a b q)
  | fromWord (data : FromWord a b q)

variable {a : W ⟶ X} {b : W ⟶ Y} {q : MonoOver Y}

/-- The descended predicate on the presented source input. -/
noncomputable def Predicate.read : Predicate a b q → MonoOver X
  | .identified e _ => reindexPredicate e.symm q
  | .along data => data.predicate
  | .fromWord data => data.predicate

/-- A partial value is compared on the same identified or descended
domain. In the word case the lift detects values in the selected output;
an epi suffices, and no stability of epis under base change is needed. -/
def Predicate.ReadsValue (v : q.obj.left ⟶ V) :
    (p : Predicate a b q) → (p.read.obj.left ⟶ V) → Prop
  | .identified _ _, f => f = v
  | .along data, f => f = data.lift ≫ v
  | .fromWord data, f => data.sourceLift ≫ f = data.targetLift ≫ v ∧
      ∀ g : data.predicate.obj.left ⟶ V, data.sourceLift ≫ g = data.targetLift ≫ v → g = f

/-- Descended partial primitive, with its value indexed by the exact
predicate used for its domain. -/
structure Guarded (a : W ⟶ X) (b : W ⟶ Y) (q : MonoOver Y) (v : q.obj.left ⟶ V) where
  domain : Predicate a b q
  value : domain.read.obj.left ⟶ V
  reads : domain.ReadsValue v value

/-- A factorization through the admitted word domain determines a guarded
value when its map to the displayed source domain is epi. -/
noncomputable def Guarded.ofWord {v : q.obj.left ⟶ V} (p : FromWord a b q) [Epi p.sourceLift]
    (f : p.predicate.obj.left ⟶ V) (hf : p.sourceLift ≫ f = p.targetLift ≫ v) :
    Guarded a b q v :=
  ⟨.fromWord p, f, hf, fun _ hg => (cancel_epi p.sourceLift).mp (hg.trans hf.symm)⟩

end WordDescent

variable {S T : Theory.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁}
variable {i : Interpretation S T} {tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁}

/-- The target input quotient in the common frame, with the ordered word
expressed at the original source sort positions. -/
def targetWord (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀)
    (σ : S.signature.SortType → T.signature.SortType) (B : O₁) (Γ : List S.signature.SortType) :=
  eqToHom (((PrimitiveRuleFrame.cast_word frame ((Γ.map σ).map (r₁.carrier B))).trans
    (congrArg (orderedCarrierWord r₀) (List.map_map (f := σ) (g := r₁.carrier B) (l := Γ)))).symm) ≫
    (PrimitiveRuleFrame.castFunctor frame).map (orderedInputPresentation r₁ (Γ.map σ) (r₁.carrier B))

/-- Express a selected value in the common mode frame at its declared result sort. -/
def framedValue (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀)
    (B : O₁) {X : r₁.Ambient} {s : T.signature.SortType} (f : X ⟶ r₁.view.obj (r₁.carrier B s)) :=
  (PrimitiveRuleFrame.castFunctor frame).map f ≫ eqToHom (PrimitiveRuleFrame.cast_view frame (r₁.carrier B s))

/-- Values used by descent after the individual program meanings have been
established. The genuine and coherent probing entrances erase to the same
values, including the domain object of the selected partial value. -/
structure SelectedPrimitiveValues (r : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁)
    (i : Interpretation S T) (B : O₁) where
  total (f : S.signature.Total) :
    (r.input ((S.signature.totalArity f).inputs.map i.onSort)).obj (r.carrier B) ⟶
      r.view.obj (r.carrier B (i.onSort (S.signature.totalArity f).output))
  quantity (q : S.signature.Quantity) :
    (r.input ((S.signature.quantityArity q).inputs.map i.onSort)).obj (r.carrier B) ⟶
      r.view.obj (r.carrier B (i.onSort (S.signature.quantityArity q).output))
  relation (s : S.signature.Rel) : MonoOver ((r.input ((S.signature.relInputs s).map i.onSort)).obj (r.carrier B))
  domain (f : S.signature.Partial) :
    MonoOver ((r.input ((S.signature.partialArity f).inputs.map i.onSort)).obj (r.carrier B))
  partialValue (f : S.signature.Partial) :
    (domain f).obj.left ⟶ r.view.obj (r.carrier B (i.onSort (S.signature.partialArity f).output))

/-- Read the values of the five original interpreted program nodes. -/
def IntrinsicProgramRealization.values {B : O₁} (p : IntrinsicProgramRealization r₁ i B) :
    SelectedPrimitiveValues r₁ i B :=
  ⟨fun f => (p.total f).val, fun q => (p.quantity q).val, fun s => (p.relation s).val,
    fun f => (p.domain f).val, fun f => (p.partialValue f).val⟩

/-- Read the original values of the probed presentation for migration. -/
def ProgramRealization.values {B : O₁} (p : ProgramRealization i tests B) :
    SelectedPrimitiveValues r₁ i B :=
  ⟨fun f => (p.total f).val, fun q => (p.quantity q).val, fun s => (p.relation s).val,
    fun f => (p.domain f).val, fun f => (p.partialValue f).val⟩

/-- The actual declared programs at one actual target. Each descends on
its own source input; there is no assertion that the two input objects
are isomorphic, even for a profile bearing a primitive. -/
structure PrimitiveValueDescent (r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀)
    (B : O₁) (p : SelectedPrimitiveValues r₁ i B) where
  frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀
  total (f : S.signature.Total) : WordDescent.Value
    (orderedInputPresentation r₀ (S.signature.totalArity f).inputs (r₁.carrier B ∘ i.onSort))
    (targetWord frame i.onSort B (S.signature.totalArity f).inputs) (framedValue frame B (p.total f))
  quantity (q : S.signature.Quantity) : WordDescent.Value
    (orderedInputPresentation r₀ (S.signature.quantityArity q).inputs (r₁.carrier B ∘ i.onSort))
    (targetWord frame i.onSort B (S.signature.quantityArity q).inputs) (framedValue frame B (p.quantity q))
  relation (s : S.signature.Rel) : WordDescent.Predicate
    (orderedInputPresentation r₀ (S.signature.relInputs s) (r₁.carrier B ∘ i.onSort))
    (targetWord frame i.onSort B (S.signature.relInputs s)) (PrimitiveRuleFrame.castPredicate frame (p.relation s))
  partialOp (f : S.signature.Partial) : WordDescent.Guarded
    (orderedInputPresentation r₀ (S.signature.partialArity f).inputs (r₁.carrier B ∘ i.onSort))
    (targetWord frame i.onSort B (S.signature.partialArity f).inputs) (PrimitiveRuleFrame.castPredicate frame (p.domain f))
    (framedValue frame B (p.partialValue f))

/-- The descent data of the genuinely evaluated nodes at an actual model. -/
abbrev ProgramDescent (r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀)
    (B : O₁) (p : IntrinsicProgramRealization r₁ i B) :=
  PrimitiveValueDescent r₀ B p.values

namespace PrimitiveValueDescent

variable {B : O₁} {p : SelectedPrimitiveValues r₁ i B}

/-- Form the independent primitive diagram on the source input presentations. -/
noncomputable def diagram (d : PrimitiveValueDescent r₀ B p) : PrimitiveDiagram r₀ (r₁.carrier B ∘ i.onSort) where
  total f := (d.total f).value
  relation s := (d.relation s).read
  domain f := (d.partialOp f).domain.read
  partialValue f := (d.partialOp f).value
  quantity q := (d.quantity q).value

end PrimitiveValueDescent

namespace ProgramDescent

variable {B : O₁}

/-- A selected translation from a primitive-free source imposes no
additional input presentation or image conditions. -/
def ofEmpty (p : IntrinsicProgramRealization r₁ i B) (frame : primitiveRuleFrame r₁ = primitiveRuleFrame r₀)
    [IsEmpty S.signature.Total] [IsEmpty S.signature.Rel]
    [IsEmpty S.signature.Partial] [IsEmpty S.signature.Quantity] : ProgramDescent r₀ B p where
  frame := frame
  total f := isEmptyElim f
  quantity q := isEmptyElim q
  relation s := isEmptyElim s
  partialOp f := isEmptyElim f

/-- The existing supported input isomorphisms give descent of every
primitive, retaining the domain objects of the corresponding predicates. -/
noncomputable def ofSupported (D : SupportedInputComparison r₀ r₁ i.onSort)
    (p : IntrinsicProgramRealization r₁ i B) : ProgramDescent r₀ B p where
  frame := D.sameFrame
  total f := ⟨(D.input B _ (DeclProfile.total f)).hom ≫ framedValue D.sameFrame B (p.total f).val, by
    rw [← Category.assoc, D.ordered]
    rfl⟩
  quantity q := ⟨(D.input B _ (DeclProfile.quantity q)).hom ≫ framedValue D.sameFrame B (p.quantity q).val, by
    rw [← Category.assoc, D.ordered]
    rfl⟩
  relation s := .identified (D.input B _ (DeclProfile.relation s)) (D.ordered B _ _)
  partialOp f := ⟨.identified (D.input B _ (DeclProfile.partialOp f)) (D.ordered B _ _),
    framedValue D.sameFrame B (p.partialValue f).val, rfl⟩

/-- On aligned presentations descent returns every old written primitive,
including the value on precisely the old displayed domain. -/
theorem ofSupported_diagram (D : SupportedInputComparison r₀ r₁ i.onSort)
    (p : ProgramRealization i tests B) (chart : Intrinsic.ProbeChart r₁ B tests) :
    (ofSupported D (.ofProbed p chart)).diagram = writtenDiagram D B p :=
  rfl

end ProgramDescent

open PrimitiveComparisonSquares SharedPullback

variable {sh : SharedSignature S.signature T.signature} {N : Type k}
variable {rk : StructureRule.{u,v,w,k,h,d} sh.signature C N}
variable {DL : SupportedInputComparison rk r₀ sh.left.onSort}
variable {DR : SupportedInputComparison rk r₁ sh.right.onSort}
variable (L : NamedPrimitiveReduct.Realization r₀ rk sh.left DL)
variable (R : NamedPrimitiveReduct.Realization r₁ rk sh.right DR)
variable (P : r₁.Category ⥤ r₀.Category)

/-- The previous probed record with its declaration-specific descents.
Conversion to genuine interpretation data additionally uses compatibility
of the chosen probe tuples with the ordered input. -/
structure ProbedRealizedInterpretationData (i : Interpretation S T)
    (tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁) where
  carrier : PullbackCarrierIdentification r₀ r₁ P i.onSort
  pull_map : PullbackCarrierMapLaw r₀ r₁ P i.onSort carrier
  reference : SharedPullback L R carrier
  programs (B : O₁) : ProgramRealization i tests B
  descent (B : O₁) : PrimitiveValueDescent r₀ B (programs B).values
  agreement (B : O₁) : PrimitiveDiagramAgreement r₀
    (PrimitiveDiagram.reindex r₀ (funext (carrier B)) (primitiveAt r₀ (P.obj B)))
    (descent B).diagram

/-- A realized interpretation with declaration-wise descent. The comparison
with the model pullback evaluates its primitives only after the independent
target programs have descended. -/
structure RealizedInterpretationData (i : Interpretation S T) where
  carrier : PullbackCarrierIdentification r₀ r₁ P i.onSort
  pull_map : PullbackCarrierMapLaw r₀ r₁ P i.onSort carrier
  reference : SharedPullback L R carrier
  programs (B : O₁) : IntrinsicProgramRealization.{u,v,w,t₁,h,d,hp,dp} r₁ i B
  descent (B : O₁) : ProgramDescent r₀ B (programs B)
  agreement (B : O₁) : PrimitiveDiagramAgreement r₀
    (PrimitiveDiagram.reindex r₀ (funext (carrier B)) (primitiveAt r₀ (P.obj B)))
    (descent B).diagram

namespace RealizedInterpretationData

variable {L R P} (I : RealizedInterpretationData L R P i)

/-- Migrate an existing declaration-wise descent while retaining its original
ambient values and diagrams. The chart fixes the actual ordered tuple action. -/
noncomputable def ofProbed (old : ProbedRealizedInterpretationData L R P i tests)
    (charts : ∀ B, Intrinsic.ProbeChart r₁ B tests) : RealizedInterpretationData L R P i where
  carrier := old.carrier
  pull_map := old.pull_map
  reference := old.reference
  programs B := .ofProbed (old.programs B) (charts B)
  descent := old.descent
  agreement := old.agreement

/-- Embed a coherent probed presentation with supported input
isomorphisms into genuine declaration-wise primitive descent. -/
noncomputable def ofAligned (old : InterpretationData L R P i tests)
    (charts : ∀ B, Intrinsic.ProbeChart r₁ B tests) : RealizedInterpretationData L R P i where
  carrier := old.carrier
  pull_map := old.pull_map
  reference := old.reference
  programs B := .ofProbed (old.programs B) (charts B)
  descent B := ProgramDescent.ofSupported old.inputs (.ofProbed (old.programs B) (charts B))
  agreement := old.agreement

/-- Read the target programs on the individual primitive profiles. -/
noncomputable abbrev target (B : O₁) := (I.descent B).diagram

/-- Recover all maps between independently referenced endpoints using the
six equations for the descended primitive diagrams. -/
noncomputable abbrev allHomEquiv {M : rk.Category} (A : ReferencedPrimitiveModel L.reduct M)
    (B : ReferencedPrimitiveModel R.reduct M) :=
  strictHomEquiv I.reference I.target I.agreement A B

/-- All invertible endpoint pairs commuting with the actual variable symbols. -/
noncomputable abbrev rawHomEquiv {M : rk.Category} {A A' : ReferencedPrimitiveModel L.reduct M}
    {B B' : ReferencedPrimitiveModel R.reduct M}
    (H : {H // SixEquations I.reference I.target A B H})
    (H' : {H // SixEquations I.reference I.target A' B' H}) :=
  comparisonHomEquiv I.reference I.target I.agreement I.pull_map H H'

/-- The fixed-interpretation readout for the descended programs. -/
theorem readout_equivalence (M : rk.Category) :
    (readout I.reference I.target I.agreement M).IsEquivalence :=
  readout_isEquivalence I.reference I.target I.agreement M

end RealizedInterpretationData

end SHIGURE.SemanticChanges.CanonicalPrimitive
