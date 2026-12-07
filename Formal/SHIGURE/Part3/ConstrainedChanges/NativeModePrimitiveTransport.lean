import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter

/-! # Actual mode transport of independently tested primitive states

Each constructor starts with the original carrier maps and primitive equations
at independently lawful endpoints. The written Laws are those of the native
model categories. Actual coefficient functors then transport the constructed
arrows. Reading back the primitive data retains the linear state, every specified
submodule and partial value, or the complete five copying preservation clauses.
No action, lift, or coefficient comparison is supplied as a conclusion field.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeModePrimitiveTransport

open CategoryTheory SHIGURE.SemanticChanges

namespace Tensor

variable {k : Type u} [CommRing k] {P : SHIGURE.SemanticChanges.TensorTheory.Presentation k}
  {R : CommAlgCat.{u} k} (A B : SHIGURE.SemanticChanges.TensorTheory.Models P R)

/-- Raw linear states are tested directly on each original total operation and quantity. -/
structure Preserves (H : ∀ s, A.obj.carrier s →ₗ[R] B.obj.carrier s) : Prop where
  /-- The original total-operation square holds on every ordered typed tuple. -/
  total (f : P.signature.Total)
    (xs : ∀ i : (s : P.signature.SortType) × Var (P.signature.totalArity f).inputs s,
      A.obj.carrier i.1) :
    H _ (A.obj.total f xs) = B.obj.total f (fun i => H i.1 (xs i))
  /-- The original quantity square holds at its declared value sort. -/
  quantity (q : P.signature.Quantity)
    (xs : ∀ i : (s : P.signature.SortType) × Var (P.signature.quantityArity q).inputs s,
      A.obj.carrier i.1) :
    H _ (A.obj.quantity q xs) = B.obj.quantity q (fun i => H i.1 (xs i))

variable {A B}

/-- The primitive equations construct a native model arrow between the independent endpoints. -/
def modelMap (H : ∀ s, A.obj.carrier s →ₗ[R] B.obj.carrier s) (h : Preserves A B H) : A ⟶ B :=
  ObjectProperty.homMk (show TensorStructure.Hom A.obj B.obj from
    { onSort := H, preservesTotal := h.total, preservesQuantity := h.quantity })

/-- The actual lawful arrow retains the original sorted linear map without an invertibility hypothesis. -/
theorem modelMap_onSort (H : ∀ s, A.obj.carrier s →ₗ[R] B.obj.carrier s)
    (h : Preserves A B H) (s : P.signature.SortType) :
    (modelMap H h).hom.onSort s = H s := rfl

/-- Every native model arrow satisfies the original raw primitive equations. -/
theorem readPreserves (f : A ⟶ B) : Preserves A B f.hom.onSort :=
  ⟨f.hom.preservesTotal, f.hom.preservesQuantity⟩

/-- Primitive reconstruction recovers the entire actual native arrow. -/
theorem modelMap_read (f : A ⟶ B) : modelMap f.hom.onSort (readPreserves f) = f :=
  ObjectProperty.hom_ext _ (TensorStructure.Hom.ext rfl)

/-- The real scalar-extension functor transports the state constructed from the primitive equations. -/
def coefficientMap {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (H : ∀ s, A.obj.carrier s →ₗ[R] B.obj.carrier s) (h : Preserves A B H) :
    (SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f).obj A ⟶ (SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f).obj B :=
  (SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f).map (modelMap H h)

/-- On every sort the actual coefficient state is mathlib scalar extension of the same raw map. -/
theorem coefficientMap_onSort {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (H : ∀ s, A.obj.carrier s →ₗ[R] B.obj.carrier s) (h : Preserves A B H)
    (s : P.signature.SortType) :
    letI : Algebra R S := f.hom.toRingHom.toAlgebra
    (coefficientMap f H h).hom.onSort s = (H s).baseChange S := rfl

/-- Both coefficient images satisfy every original required tensor Law. -/
theorem coefficientMap_endpointLaws {S : CommAlgCat.{u} k} (f : R ⟶ S) :
    SHIGURE.SemanticChanges.TensorTheory.modelsProperty P S ((SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f).obj A).obj ∧
      SHIGURE.SemanticChanges.TensorTheory.modelsProperty P S ((SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f).obj B).obj :=
  ⟨((SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f).obj A).property,
    ((SHIGURE.SemanticChanges.TensorTheory.coefficientChange P f).obj B).property⟩

end Tensor

namespace Specified

variable {k : Type u} [CommRing k] {P : TensorTheory.Specified.Presentation k}
  {R : CommAlgCat.{u} k} {A B : TensorTheory.Specified.Models P R}

/-- All original relation, domain and whole partial-value conditions construct the actual diagram arrow. -/
def modelMap (H : TensorDomainStructure.LinearArrow A.obj B.obj) : A ⟶ B :=
  ObjectProperty.homMk
    (TensorDomainStructure.homOfLinearMaps H.underlying H.relation H.domain H.value)

/-- Reading the constructed arrow restores the entire primitive linear state and its three extra clauses. -/
theorem read_modelMap (H : TensorDomainStructure.LinearArrow A.obj B.obj) :
    TensorDomainStructure.readLinearArrow (modelMap H).hom = H :=
  (TensorDomainStructure.diagramHomEquiv A.obj B.obj).apply_symm_apply H

/-- The actual specified-domain coefficient functor transports the original partial values as well as the total state. -/
def coefficientMap {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (H : TensorDomainStructure.LinearArrow A.obj B.obj) :
    (TensorTheory.Specified.coefficientChange P f).obj A ⟶
      (TensorTheory.Specified.coefficientChange P f).obj B :=
  (TensorTheory.Specified.coefficientChange P f).map (modelMap H)

/-- Every sorted carrier state is the scalar extension of the original raw linear map. -/
theorem coefficientMap_onSort {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (H : TensorDomainStructure.LinearArrow A.obj B.obj) (s : P.signature.SortType) :
    letI : Algebra R S := f.hom.toRingHom.toAlgebra
    (((coefficientMap f H).hom).val s).hom = (H.underlying.onSort s).baseChange S := rfl

/-- The transported raw diagram retains all relation, domain and partial-value preservation data. -/
def coefficientPrimitiveState {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (H : TensorDomainStructure.LinearArrow A.obj B.obj) :
    TensorDomainStructure.LinearArrow
      ((TensorTheory.Specified.coefficientChange P f).obj A).obj
      ((TensorTheory.Specified.coefficientChange P f).obj B).obj :=
  TensorDomainStructure.readLinearArrow (coefficientMap f H).hom

/-- Reconstructing from every transported primitive clause recovers the same whole coefficient arrow. -/
theorem coefficientPrimitiveState_recovery {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (H : TensorDomainStructure.LinearArrow A.obj B.obj) :
    modelMap (coefficientPrimitiveState f H) = coefficientMap f H :=
  ObjectProperty.hom_ext _
    ((TensorDomainStructure.diagramHomEquiv _ _).symm_apply_apply (coefficientMap f H).hom)

end Specified

namespace Copying

open AlgebraicGeometry
variable {S T : Theory.{u}} {X Y : Scheme.{u}}
  (i : Interpretation S T) {A : CopyingTheory.Models S X} {B : CopyingTheory.Models T X}

/-- The actual copying coefficient functors and native interchange transport an independently tested sheaf state. -/
def coefficientModelMap (f : Y ⟶ X) (H : CopyingTheory.PrimitiveModelMap i A B) :
    (SHIGURE.Copying.restrictCopyingCoefficients S f).obj A ⟶
      (CopyingTheory.pullback i Y).obj ((SHIGURE.Copying.restrictCopyingCoefficients T f).obj B) :=
  (SHIGURE.Copying.restrictCopyingCoefficients S f).map H.toModelHom ≫
    (CopyingTheory.interchange i f).hom.app B

/-- The complete five-clause primitive state is read from that actual coefficient arrow, with no splitting condition on the state. -/
def coefficientPrimitiveState (f : Y ⟶ X) (H : CopyingTheory.PrimitiveModelMap i A B) :
    CopyingTheory.PrimitiveModelMap i
      ((SHIGURE.Copying.restrictCopyingCoefficients S f).obj A)
      ((SHIGURE.Copying.restrictCopyingCoefficients T f).obj B) :=
  CopyingTheory.PrimitiveModelMap.ofModelHom (coefficientModelMap i f H)

/-- Primitive reconstruction recovers the entire original coefficient arrow and its native interchange. -/
theorem coefficientPrimitiveState_recovery (f : Y ⟶ X) (H : CopyingTheory.PrimitiveModelMap i A B) :
    (coefficientPrimitiveState i f H).toModelHom = coefficientModelMap i f H :=
  CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom _

/-- Every transported carrier sheaf morphism is the corresponding map of the actual native coefficient arrow. -/
theorem coefficientPrimitiveState_onSort (f : Y ⟶ X)
    (H : CopyingTheory.PrimitiveModelMap i A B) (s : S.signature.SortType) :
    (coefficientPrimitiveState i f H).val s = (coefficientModelMap i f H).hom.onSort s := rfl

end Copying

end SHIGURE.ConstrainedChanges.NativeModePrimitiveTransport
