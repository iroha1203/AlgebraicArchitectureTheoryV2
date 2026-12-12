import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaEndpointFiber
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaSharedReduct
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Original fixed tensor translations with one whole shared primitive reduct

Both independent endpoint models lie in the existing native shared-reduct
fibers. The original carrier family preserves the translated primitive
equations and acts as identity on that shared reduct. Its comparison and
strict endpoint fiber use the same original primitive carrier maps.

## Implementation notes

Both branches use the actual fixed-reduct pullback square of the original
tensor realization. Defining a fixed translation from variable-sort maps alone
would lose the complete shared reduction, which is used here to recover every
original comparison and the strict fiber.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.SharedPrimitiveChange

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P Q : Presentation k} {K : Signature.{u}}
  (i : Interpretation P Q)
  (left : Subsignature K P.signature) (right : Subsignature K Q.signature)
  (kept : ComparisonWitness (i.comp (sharedNameInterpretation left left))
    (sharedNameInterpretation left right))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

include kept in
/-- The retained interpretation in Construction 7.5 makes reduction commute with pullback. -/
private theorem square :
    fixedReduct (P := Q) right R ⋙ 𝟭 _ = modelPullback i R ⋙ fixedReduct (P := P) left R := by
  simpa only [Functor.comp_id] using (fixedWitnessPullbackSquare i left right kept R).symm

/-- Pullback on the original whole shared-reduct fibers, using the retained native program proof. -/
abbrev pullback : FixedModels (P := Q) right R data ⥤ FixedModels (P := P) left R data :=
  NativeFixedReduct.transport (fixedReduct (P := Q) right R) (fixedReduct (P := P) left R)
    (modelPullback i R) (𝟭 _) (square i left right kept R) data

/-- The original primitive families fixing the shared reduct are all maps in the actual fixed model fiber. -/
abbrev primitiveMapEquiv :=
  NativeFixedReduct.primitiveMapEquiv (fixedReduct (P := P) left R) (fixedReduct (P := Q) right R)
    (modelPullback i R) (square i left right kept R) data (PrimitiveModelMap.modelHomEquiv i)

local notation "readFixed" => primitiveMapEquiv i left right kept R data
local notation "originalPullback" => pullback i left right kept R data

/-- All independent original fixed endpoint models, maps, and invertible comparisons. -/
abbrev ComparisonGroupoid := FixedPrimitiveChange.ComparisonGroupoid readFixed

local notation "mixed" => ComparisonGroupoid i left right kept R data

/-- The actual original fixed-pullback comma core, with the common native reduct fixed. -/
def comparisonEquivalence :
    mixed ≌ Core (Comma (𝟭 (FixedModels (P := P) left R data)) originalPullback) :=
  FixedPrimitiveChange.comparisonEquivalence readFixed

/-- The original linear square for the two independent fixed-endpoint isomorphisms. -/
def carrierSquare (X Y : mixed) (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) : Prop :=
  ∀ s, (Y.state.val.val s).comp (a.hom.val.hom.onSort s) =
    (b.hom.val.hom.onSort (i.onSort s)).comp (X.state.val.val s)

/-- The original carrier equations hold exactly when the full native comparison square commutes. -/
theorem carrierSquare_iff (X Y : mixed) (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    carrierSquare i left right kept R data X Y a b ↔
      a.hom ≫ readFixed Y.source Y.target Y.state =
        readFixed X.source X.target X.state ≫ (originalPullback).map b.hom := by
  constructor
  · intro sq
    apply Functor.Fiber.hom_ext
    apply ObjectProperty.hom_ext
    apply TensorStructure.Hom.ext
    funext s
    exact sq s
  · intro sq s
    exact congrArg (fun h : X.source ⟶ (originalPullback).obj Y.target => h.val.hom.onSort s) sq

/-- Classify every fixed comparison by both independent original isomorphisms and the carrier square. -/
def comparisonHomEquiv (X Y : mixed) :
    FixedPrimitiveChange.Comparison (carrierSquare i left right kept R data X Y) ≃ (X ⟶ Y) :=
  FixedPrimitiveChange.Comparison.homEquiv readFixed (carrierSquare_iff i left right kept R data X Y)

/-- Imposing equality of both original fixed endpoint models recovers the discrete whole native Hom. -/
def strictEndpointEquivalence
    (A : FixedModels (P := P) left R data) (B : FixedModels (P := Q) right R data) :
    FixedPrimitiveChange.StrictEndpointFiber readFixed A B ≌ Discrete (A ⟶ (originalPullback).obj B) :=
  FixedPrimitiveChange.strictEndpointEquivalence readFixed A B

end SHIGURE.SemanticChanges.TensorTheory.SharedPrimitiveChange

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.SharedPrimitiveChange

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P Q : Presentation k} {K : Signature.{u}}
  (i : Interpretation P Q)
  (left : Subsignature K P.signature) (right : Subsignature K Q.signature)
  (program : TensorTheory.ComparisonWitness
    (i.comp (RawShared.inclusion left)).program (RawShared.inclusion right).program)
  (relations : ∀ r, i.relation (left.val.onRel r) = right.val.onRel r)
  (partials : ∀ p, i.partialOp (left.val.onPartial p) = right.val.onPartial p)
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

include program relations partials in
/-- Preservation of the program, relations and partial operations supplies the same
reduction square for the specified domains of Construction 7.5. -/
private theorem square :
    fixedReduct (P := Q) right R ⋙ 𝟭 _ = Specified.pullback i R ⋙ fixedReduct (P := P) left R := by
  simpa only [Functor.comp_id] using (RawShared.fixedPullbackSquare i left right program relations partials R).symm

/-- The original whole-submodule primitive maps fixing the shared reduct supply all fixed native maps. -/
abbrev primitiveMapEquiv :=
  NativeFixedReduct.primitiveMapEquiv (fixedReduct (P := P) left R) (fixedReduct (P := Q) right R)
    (Specified.pullback i R) (square i left right program relations partials R) data
    (PrimitiveModelMap.modelHomEquiv i)

local notation "readFixed" => primitiveMapEquiv i left right program relations partials R data
local notation "originalPullback" => RawShared.fixedPullback i left right program relations partials R data

/-- All original specified-domain fixed endpoints, maps and invertible comparisons. -/
abbrev ComparisonGroupoid := FixedPrimitiveChange.ComparisonGroupoid readFixed

local notation "mixed" => ComparisonGroupoid i left right program relations partials R data

/-- The fixed comparison presents the whole original comma core of native model fibers. -/
def comparisonEquivalence :
    mixed ≌ Core (Comma (𝟭 (FixedModels (P := P) left R data)) originalPullback) :=
  FixedPrimitiveChange.comparisonEquivalence readFixed

/-- The original carrier square for the two independent isomorphisms of fixed specified diagrams. -/
def carrierSquare (X Y : mixed) (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) : Prop :=
  ∀ s, (Y.state.val.val s).comp (a.hom.val.hom.val s).hom =
    (b.hom.val.hom.val (i.program.onSort s)).hom.comp (X.state.val.val s)

/-- The original carrier equations hold exactly when the full native comparison square commutes. -/
theorem carrierSquare_iff (X Y : mixed) (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    carrierSquare i left right program relations partials R data X Y a b ↔
      a.hom ≫ readFixed Y.source Y.target Y.state =
        readFixed X.source X.target X.state ≫ (originalPullback).map b.hom := by
  constructor
  · intro sq
    apply Functor.Fiber.hom_ext
    apply ObjectProperty.hom_ext
    apply TensorDomainStructure.hom_ext
    intro s
    exact sq s
  · intro sq s
    exact congrArg (fun h : X.source ⟶ (originalPullback).obj Y.target => (h.val.hom.val s).hom) sq

/-- Classify every comparison by both original fixed native endpoint isomorphisms and the carrier square. -/
def comparisonHomEquiv (X Y : mixed) :
    FixedPrimitiveChange.Comparison (carrierSquare i left right program relations partials R data X Y) ≃
      (X ⟶ Y) :=
  FixedPrimitiveChange.Comparison.homEquiv readFixed
    (carrierSquare_iff i left right program relations partials R data X Y)

/-- Imposing equality of both original specified endpoint models recovers every whole native fixed Hom. -/
def strictEndpointEquivalence
    (A : FixedModels (P := P) left R data) (B : FixedModels (P := Q) right R data) :
    FixedPrimitiveChange.StrictEndpointFiber readFixed A B ≌ Discrete (A ⟶ (originalPullback).obj B) :=
  FixedPrimitiveChange.strictEndpointEquivalence readFixed A B

end SHIGURE.SemanticChanges.TensorTheory.Specified.SharedPrimitiveChange
