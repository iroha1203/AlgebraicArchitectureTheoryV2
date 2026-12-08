import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback

/-! # Degree-free primitive sheaf changes at a fixed interpretation -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels

open AlgebraicGeometry CategoryTheory SHIGURE.SemanticChanges

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- The independent carrier maps of a primitive change between original models. -/
abbrev InterpretedCarrierMaps (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T) :=
  ∀ s, A.str.carrier s ⟶ B.str.carrier (i.onSort s)

/-- The translated primitive equations on every original scheme-valued test. -/
def PreservesOnTests (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T)
    (H : InterpretedCarrierMaps i A B) : Prop :=
  ∀ (Y : Scheme.{u}) (g : Y ⟶ X), PrimitivePreserves i (A.toModel Y g) (B.toModel Y g)
    (fun s x => x ≫ (Scheme.Modules.pullback g).map (H s))

/-- A degree-free primitive state consists of the raw sheaf maps and their literal equations. -/
structure PrimitiveStateMap (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T) where
  /-- The independently supplied sheaf map at each original source sort. -/
  onSort : InterpretedCarrierMaps i A B
  /-- Construction 7.5's translated equations on the original scheme-valued tests. -/
  preserves : PreservesOnTests i A B onSort

namespace PrimitiveStateMap

variable {i : Interpretation S T} {A : LocallyFreePolynomialModels X S}
  {B : LocallyFreePolynomialModels X T}

/-- Each raw map is determined by its full sheaf carrier family. -/
@[ext] theorem ext {H K : PrimitiveStateMap i A B} (same : H.onSort = K.onSort) : H = K := by
  cases H
  cases K
  cases same
  rfl

/-- The literal equations give a Hom into the original unrestricted interpretation pullback. -/
def toHom (H : PrimitiveStateMap i A B) : A ⟶ B.interpretationPullback i :=
  interpretedHomOfNative i A B H.onSort (fun Y g => (H.preserves Y g).toModelHom)
    (fun _ _ _ _ => rfl)

/-- Every original pullback Hom gives the same raw sheaf maps and translated equations. -/
def ofHom (H : A ⟶ B.interpretationPullback i) : PrimitiveStateMap i A B where
  onSort := H.onSort
  preserves Y g := (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    ⟨interpretedNativeHom i H Y g, fun _ _ => rfl⟩

/-- `toHom` normalizes its carrier projection to the supplied primitive maps. -/
@[simp] theorem toHom_onSort (H : PrimitiveStateMap i A B) : H.toHom.onSort = H.onSort := rfl

/-- `ofHom` normalizes its carrier projection to the original native maps. -/
@[simp] theorem ofHom_onSort (H : A ⟶ B.interpretationPullback i) : (ofHom H).onSort = H.onSort := rfl

/-- The raw round trip normalizes to the supplied primitive state. -/
@[simp] theorem ofHom_toHom (H : PrimitiveStateMap i A B) : ofHom H.toHom = H :=
  ext rfl

/-- The native round trip normalizes to the supplied model Hom. -/
@[simp] theorem toHom_ofHom (H : A ⟶ B.interpretationPullback i) : (ofHom H).toHom = H :=
  Hom.ext rfl

/-- Strictly fixing both original endpoints recovers the entire original model Hom set. -/
def homEquiv (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T) :
    PrimitiveStateMap i A B ≃ (A ⟶ (interpretationPullbackFunctor i).obj B) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofHom_toHom
  right_inv := toHom_ofHom

end PrimitiveStateMap

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
