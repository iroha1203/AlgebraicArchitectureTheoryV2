import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicPrimitivePrograms
import Formal.SHIGURE.Part3.SemanticChanges.SelectedWordDescents
import Formal.SHIGURE.Part3.SemanticChanges.OriginalInterpretationData

/-!
# Descending individual translated primitives from the ordered input

The source and target may present different quotients of the ordered
word, even at a used profile. A total value descends when its composite
from the word factors through the source presentation. The original program
can also be computed directly on the actual source profile. Its relations and
guards are then read from their original formula sieves. A target predicate
transported along an input comparison uses its actual inverse image.
-/

open CategoryTheory

universe u v w t₀ t₁ h d hp dp k

namespace SHIGURE.SemanticChanges.CanonicalPrimitive


variable {S T : Theory.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁}
variable {i : Interpretation S T} {tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁}

/-- Read the values of the five original interpreted program nodes. -/
noncomputable def IntrinsicProgramRealization.values {B : O₁} (p : IntrinsicProgramRealization r₁ i B) :
    SelectedPrimitiveValues r₁ i B :=
  ⟨fun f => (p.total f).val, fun q => (p.quantity q).val, fun s => (p.relation s).val,
    fun f => (p.domain f).val, fun f => (p.partialValue f).val⟩

/-- Read the arrows and monos reported by an input-point presentation. -/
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

end ProgramDescent

end SHIGURE.SemanticChanges.CanonicalPrimitive
