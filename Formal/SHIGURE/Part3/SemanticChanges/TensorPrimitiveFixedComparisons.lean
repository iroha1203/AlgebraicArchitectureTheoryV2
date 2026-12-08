import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaEndpointFiber
import Formal.SHIGURE.Part3.SemanticChanges.TensorPrimitiveModelMaps

/-! # Whole fixed-interpretation comparisons in both native tensor modes

The primitive object data are independent linear carriers with the translated
equations of the native mode. The comparison retains both full native model
isomorphisms and their original linear square at every sort.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {P Q : Presentation k}

/-- Both original endpoint models and the translated tensor primitive equations. -/
abbrev PrimitiveComparisonGroupoid (i : Interpretation P Q) :=
  FixedPrimitiveChange.ComparisonGroupoid (PrimitiveModelMap.modelHomEquiv (R := R) i)

/-- Every original linear change and comparison at the same interpretation. -/
def primitiveComparisonEquivalence (i : Interpretation P Q) :
    PrimitiveComparisonGroupoid (R := R) i ≌ Core (Comma (𝟭 (Models P R)) (modelPullback i R)) :=
  FixedPrimitiveChange.comparisonEquivalence (PrimitiveModelMap.modelHomEquiv i)

/-- The original carrier square between two independent model isomorphisms. -/
def primitiveComparisonSquare (i : Interpretation P Q)
    (X Y : PrimitiveComparisonGroupoid (R := R) i)
    (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) : Prop :=
  ∀ s, (Y.state.val s).comp (a.hom.hom.onSort s) =
    (b.hom.hom.onSort (i.onSort s)).comp (X.state.val s)

/-- The original carrier squares are exactly the native comparison equations. -/
theorem primitiveComparisonSquare_iff (i : Interpretation P Q)
    (X Y : PrimitiveComparisonGroupoid (R := R) i)
    (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    primitiveComparisonSquare i X Y a b ↔
      a.hom ≫ Y.state.toModelHom = X.state.toModelHom ≫ (modelPullback i R).map b.hom := by
  constructor
  · intro square
    apply ObjectProperty.hom_ext
    apply TensorStructure.Hom.ext
    funext s
    exact square s
  · intro square s
    exact congrArg (fun h : X.source ⟶ (modelPullback i R).obj Y.target => h.hom.onSort s) square

/-- The two original endpoint model isomorphisms and their carrier square. -/
abbrev PrimitiveComparison (i : Interpretation P Q) (X Y : PrimitiveComparisonGroupoid (R := R) i) :=
  FixedPrimitiveChange.Comparison (primitiveComparisonSquare i X Y)

/-- Raw comparison data recover all morphisms of the fixed-interpretation groupoid. -/
def primitiveComparisonHomEquiv (i : Interpretation P Q)
    (X Y : PrimitiveComparisonGroupoid (R := R) i) : PrimitiveComparison i X Y ≃ (X ⟶ Y) :=
  FixedPrimitiveChange.Comparison.homEquiv (PrimitiveModelMap.modelHomEquiv i)
    (primitiveComparisonSquare_iff i X Y)

/-- The actual fiber fixing both original tensor models by equality. -/
abbrev PrimitiveStrictEndpointFiber (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :=
  FixedPrimitiveChange.StrictEndpointFiber (PrimitiveModelMap.modelHomEquiv i) A B

/-- Fixing both original tensor models recovers the discrete category of all their native Homs. -/
def primitiveStrictEndpointEquivalence (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :
    PrimitiveStrictEndpointFiber i A B ≌ Discrete (A ⟶ (modelPullback i R).obj B) :=
  FixedPrimitiveChange.strictEndpointEquivalence (PrimitiveModelMap.modelHomEquiv i) A B

/-- Reading the strict object built from any model map preserves each entire linear carrier map. -/
@[simp] theorem primitiveStrictEndpoint_inverse_onSort
    (i : Interpretation P Q) {A : Models P R} {B : Models Q R}
    (f : A ⟶ (modelPullback i R).obj B) (s : P.signature.SortType) :
    (((primitiveStrictEndpointEquivalence i A B).inverse.obj (Discrete.mk f)).1.state.val s) =
      f.hom.onSort s := rfl

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k} {P Q : Presentation k}

/-- Both original endpoint models and the whole-submodule primitive preservation equations. -/
abbrev PrimitiveComparisonGroupoid (i : Interpretation P Q) :=
  FixedPrimitiveChange.ComparisonGroupoid (PrimitiveModelMap.modelHomEquiv (R := R) i)

/-- Every original specified-domain change and comparison at the same interpretation. -/
def primitiveComparisonEquivalence (i : Interpretation P Q) :
    PrimitiveComparisonGroupoid (R := R) i ≌ Core (Comma (𝟭 (Models P R)) (pullback i R)) :=
  FixedPrimitiveChange.comparisonEquivalence (PrimitiveModelMap.modelHomEquiv i)

/-- The original linear carrier square of two model isomorphisms preserving the specified domains. -/
def primitiveComparisonSquare (i : Interpretation P Q)
    (X Y : PrimitiveComparisonGroupoid (R := R) i)
    (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) : Prop :=
  ∀ s, (Y.state.val s).comp (a.hom.hom.val s).hom =
    (b.hom.hom.val (i.program.onSort s)).hom.comp (X.state.val s)

/-- The original linear squares recover precisely the entire native comparison equations. -/
theorem primitiveComparisonSquare_iff (i : Interpretation P Q)
    (X Y : PrimitiveComparisonGroupoid (R := R) i)
    (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    primitiveComparisonSquare i X Y a b ↔
      a.hom ≫ Y.state.toModelHom = X.state.toModelHom ≫ (pullback i R).map b.hom := by
  constructor
  · intro square
    apply ObjectProperty.hom_ext
    apply TensorDomainStructure.hom_ext
    intro s
    exact square s
  · intro square s
    exact congrArg (fun h : X.source ⟶ (pullback i R).obj Y.target => (h.hom.val s).hom) square

/-- Both native endpoint isomorphisms and their original carrier square at each sort. -/
abbrev PrimitiveComparison (i : Interpretation P Q) (X Y : PrimitiveComparisonGroupoid (R := R) i) :=
  FixedPrimitiveChange.Comparison (primitiveComparisonSquare i X Y)

/-- Raw comparisons recover all isomorphism squares at the original fixed interpretation. -/
def primitiveComparisonHomEquiv (i : Interpretation P Q)
    (X Y : PrimitiveComparisonGroupoid (R := R) i) : PrimitiveComparison i X Y ≃ (X ⟶ Y) :=
  FixedPrimitiveChange.Comparison.homEquiv (PrimitiveModelMap.modelHomEquiv i)
    (primitiveComparisonSquare_iff i X Y)

/-- The actual fiber fixing both original specified-domain models by equality. -/
abbrev PrimitiveStrictEndpointFiber (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :=
  FixedPrimitiveChange.StrictEndpointFiber (PrimitiveModelMap.modelHomEquiv i) A B

/-- Fixing both original specified-domain models recovers the discrete category of all their native Homs. -/
def primitiveStrictEndpointEquivalence (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :
    PrimitiveStrictEndpointFiber i A B ≌ Discrete (A ⟶ (pullback i R).obj B) :=
  FixedPrimitiveChange.strictEndpointEquivalence (PrimitiveModelMap.modelHomEquiv i) A B

/-- Reading back any inserted native Hom recovers its entire original linear family. -/
@[simp] theorem primitiveStrictEndpoint_inverse_onSort
    (i : Interpretation P Q) {A : Models P R} {B : Models Q R}
    (f : A ⟶ (pullback i R).obj B) (s : P.signature.SortType) :
    (((primitiveStrictEndpointEquivalence i A B).inverse.obj (Discrete.mk f)).1.state.val s) =
      (f.hom.val s).hom := rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified
