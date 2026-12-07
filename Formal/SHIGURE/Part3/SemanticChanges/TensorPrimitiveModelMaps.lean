import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDomainFamily

/-! # Independent primitive linear maps in the native tensor modes

The source and target models are chosen independently. Raw linear carrier
maps satisfy the translated primitive equations before any native model
arrow is constructed. Specified relations and domains are tested on their
entire submodules, including inputs that are not pure tensors.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The total and quantity equations on independent linear carrier maps. -/
structure PrimitiveLinearPreserves {sig : Signature.{u}} (A B : TensorStructure R sig)
    (H : ∀ s, A.carrier s →ₗ[R] B.carrier s) : Prop where
  /-- The full tuple equation for each total primitive. -/
  total (f : sig.Total) (xs : ∀ j : TensorPosition (sig.totalArity f).inputs,
      A.carrier j.1) :
    H _ (A.total f xs) = B.total f (fun j => H j.1 (xs j))
  /-- The full tuple equation for each quantity, at its declared output sort. -/
  quantity (q : sig.Quantity) (xs : ∀ j : TensorPosition (sig.quantityArity q).inputs,
      A.carrier j.1) :
    H _ (A.quantity q xs) = B.quantity q (fun j => H j.1 (xs j))

/-- Construct the native tensor structure map from its original primitive equations. -/
def PrimitiveLinearPreserves.toHom {sig : Signature.{u}} {A B : TensorStructure R sig}
    {H : ∀ s, A.carrier s →ₗ[R] B.carrier s} (h : PrimitiveLinearPreserves A B H) : A ⟶ B where
  onSort := H
  preservesTotal := h.total
  preservesQuantity := h.quantity

variable {P Q : Presentation k}

/-- The original linear carrier maps, at the translated target sorts. -/
abbrev CarrierMaps (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :=
  ∀ s, A.obj.carrier s →ₗ[R] B.obj.carrier (i.onSort s)

/-- The written primitive equations evaluated by the native tensor substitution. -/
abbrev TranslatedPreserves (i : Interpretation P Q) (A : Models P R) (B : Models Q R)
    (H : CarrierMaps i A B) :=
  PrimitiveLinearPreserves A.obj ((modelPullback i R).obj B).obj H

/-- Independent tensor carrier maps satisfying every translated primitive equation. -/
def PrimitiveModelMap (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :=
  {H : CarrierMaps i A B // TranslatedPreserves i A B H}

namespace PrimitiveModelMap

variable {i : Interpretation P Q} {A : Models P R} {B : Models Q R}

/-- Recover the actual Law-model arrow using the original linear maps. -/
def toModelHom (H : PrimitiveModelMap i A B) : A ⟶ (modelPullback i R).obj B :=
  ObjectProperty.homMk H.property.toHom

/-- Every native Law-model arrow supplies the original translated equations. -/
def ofModelHom (h : A ⟶ (modelPullback i R).obj B) : PrimitiveModelMap i A B :=
  ⟨h.hom.onSort, ⟨h.hom.preservesTotal, h.hom.preservesQuantity⟩⟩

/-- Construction preserves the entire original linear map at each sort. -/
@[simp] theorem toModelHom_onSort (H : PrimitiveModelMap i A B) (s) :
    H.toModelHom.hom.onSort s = H.val s := rfl

/-- The complete independent raw carrier family is recovered. -/
@[simp] theorem ofModelHom_toModelHom (H : PrimitiveModelMap i A B) :
    ofModelHom H.toModelHom = H := Subtype.ext rfl

/-- Reading and reconstructing returns the whole original native arrow. -/
@[simp] theorem toModelHom_ofModelHom (h : A ⟶ (modelPullback i R).obj B) :
    (ofModelHom h).toModelHom = h :=
  ObjectProperty.hom_ext _ (TensorStructure.Hom.ext rfl)

/-- All native tensor model maps are exactly the independently preserving linear families. -/
def modelHomEquiv (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :
    PrimitiveModelMap i A B ≃ (A ⟶ (modelPullback i R).obj B) where
  toFun := toModelHom
  invFun := ofModelHom
  left_inv := ofModelHom_toModelHom
  right_inv := toModelHom_ofModelHom

/-- The translated total equation uses the actual program over the coefficient algebra. -/
theorem total_program (H : PrimitiveModelMap i A B) (f : P.signature.Total)
    (xs : ∀ j : TensorPosition (P.signature.totalArity f).inputs, A.obj.carrier j.1) :
    H.val _ (A.obj.total f xs) =
      operation B.obj i.onSort (P.signature.totalArity f)
        ((i.total f).mapScalars (algebraMap k R)) (fun j => H.val j.1 (xs j)) :=
  H.property.total f xs

end PrimitiveModelMap

namespace Specified

variable {P Q : Presentation k} {R : CommAlgCat.{u} k}

/-- Independent linear maps into the translated native specified-domain carrier modules. -/
abbrev CarrierMaps (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :=
  ∀ s, A.obj.carrier s →ₗ[R] ((pullback i R).obj B).obj.carrier s

/-- All translated primitive equations on the original linear maps and whole submodules. -/
structure TranslatedPreserves (i : Interpretation P Q) (A : Models P R) (B : Models Q R)
    (H : CarrierMaps i A B) : Prop where
  /-- Total and quantity equations are evaluated by the actual translated programs. -/
  primitive : PrimitiveLinearPreserves A.obj.toTensorStructure
    ((pullback i R).obj B).obj.toTensorStructure H
  /-- Every element of each relation submodule maps into its translated target relation. -/
  relation (r : P.signature.Rel) (x : A.obj.rel r) :
    TensorDomainStructure.inputMap primitive.toHom (P.signature.relInputs r) x ∈
      ((pullback i R).obj B).obj.rel r
  /-- Every element of each partial domain maps into its translated target domain. -/
  domain (p : P.signature.Partial) (x : A.obj.dom p) :
    TensorDomainStructure.inputMap primitive.toHom (P.signature.partialArity p).inputs x ∈
      ((pullback i R).obj B).obj.dom p
  /-- Partial values commute on the entire source domain after its actual factorization. -/
  value (p : P.signature.Partial) (x : A.obj.dom p) :
    H _ (A.obj.partialValue p x) = ((pullback i R).obj B).obj.partialValue p
      (TensorDomainStructure.factorThrough (TensorDomainStructure.inputMap primitive.toHom _)
        (domain p) x)

/-- A raw specified-domain comparison retains the original linear maps and equations. -/
def PrimitiveModelMap (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :=
  {H : CarrierMaps i A B // TranslatedPreserves i A B H}

namespace PrimitiveModelMap

variable {i : Interpretation P Q} {A : Models P R} {B : Models Q R}

/-- Whole-submodule preservation constructs the native diagram arrow and hence the model arrow. -/
def toModelHom (H : PrimitiveModelMap i A B) : A ⟶ (pullback i R).obj B :=
  ObjectProperty.homMk (TensorDomainStructure.homOfLinearMaps H.property.primitive.toHom
    H.property.relation H.property.domain H.property.value)

/-- Read all original linear maps and submodule equations from any native model arrow. -/
def ofModelHom (h : A ⟶ (pullback i R).obj B) : PrimitiveModelMap i A B := by
  let d := TensorDomainStructure.readLinearArrow h.hom
  exact ⟨d.underlying.onSort, {
    primitive := ⟨d.underlying.preservesTotal, d.underlying.preservesQuantity⟩
    relation := d.relation
    domain := d.domain
    value := d.value }⟩

/-- The constructed native model arrow retains every original linear carrier map. -/
@[simp] theorem toModelHom_onSort (H : PrimitiveModelMap i A B) (s) :
    (H.toModelHom.hom.val s).hom = H.val s := rfl

/-- All original raw maps survive their native-arrow round trip. -/
@[simp] theorem ofModelHom_toModelHom (H : PrimitiveModelMap i A B) :
    ofModelHom H.toModelHom = H := Subtype.ext rfl

/-- Every original native diagram arrow is reconstructed in full. -/
@[simp] theorem toModelHom_ofModelHom (h : A ⟶ (pullback i R).obj B) :
    (ofModelHom h).toModelHom = h :=
  ObjectProperty.hom_ext _ (TensorDomainStructure.hom_ext fun _ => rfl)

/-- All native specified-domain maps are recovered from the translated whole-submodule conditions. -/
def modelHomEquiv (i : Interpretation P Q) (A : Models P R) (B : Models Q R) :
    PrimitiveModelMap i A B ≃ (A ⟶ (pullback i R).obj B) where
  toFun := toModelHom
  invFun := ofModelHom
  left_inv := ofModelHom_toModelHom
  right_inv := toModelHom_ofModelHom

end PrimitiveModelMap
end Specified
end SHIGURE.SemanticChanges.TensorTheory
