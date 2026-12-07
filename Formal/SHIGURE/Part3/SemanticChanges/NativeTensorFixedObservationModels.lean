import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorFixedObservationRead

/-! # Designated observations in the native fixed tensor model categories -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeTensorObservation

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R] {K : Signature.{u}}

/-- Evaluate a full tensor reduct at one original carrier module. -/
def tensorCarrierAt (s : K.SortType) : TensorStructure R K ⥤ ModuleCat.{u} R where
  obj A := A.carrier s
  map f := ModuleCat.ofHom (f.onSort s)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluate a tensor diagram reduct at one original carrier module. -/
def diagramCarrierAt (s : K.SortType) : TensorDomainStructure.Diagrams R K ⥤ ModuleCat.{u} R where
  obj A := A.carrier s
  map f := f.val s
  map_id _ := rfl
  map_comp _ _ := rfl

end SHIGURE.SemanticChanges.NativeTensorObservation

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k) {data : TensorStructure R K}

/-- Identify a retained output with its prescribed carrier in the fixed whole reduct. -/
def fixedObservationOutput (A : FixedModels n R data) {s : P.signature.SortType} {r : K.SortType}
    (named : s = n.val.onSort r) : A.val.obj.carrier s = data.carrier r :=
  (congrArg A.val.obj.carrier named).trans (congrArg (tensorCarrierAt r).obj A.property)

/-- The fixed ordinary tensor fiber map is the identity on the designated value module. -/
theorem fixedObservationOutput_map {A B : FixedModels n R data} (h : A ⟶ B)
    {s : P.signature.SortType} {r : K.SortType} (named : s = n.val.onSort r)
    (x : A.val.obj.carrier s) :
    (eqToHom (fixedObservationOutput n R B named)).hom (h.val.hom.onSort s x) =
      (eqToHom (fixedObservationOutput n R A named)).hom x := by
  subst s
  have fixed := (NativeFixedReduct.homEquiv (fixedReduct n R) A B h).property
  have e := fixedCarrier_read (fixedReduct n R) (tensorCarrierAt r) A B fixed x
  rw [map_eqToHom_carrier, map_eqToHom_carrier] at e
  exact e

/-- Evaluate the designated original tensor operation in its common prescribed value module. -/
def fixedObservationRead (A : FixedModels n R data) (o : P.signature.Total) {r : K.SortType}
    (named : (P.signature.totalArity o).output = n.val.onSort r)
    (xs : ∀ i : TensorPosition (P.signature.totalArity o).inputs, A.val.obj.carrier i.1) :
    data.carrier r :=
  totalRead A.val.obj o (fixedObservationOutput n R A named) xs

/-- All actual native ordinary fixed maps preserve the designated original operation. -/
theorem fixedObservationRead_map {A B : FixedModels n R data} (h : A ⟶ B)
    (o : P.signature.Total) {r : K.SortType}
    (named : (P.signature.totalArity o).output = n.val.onSort r)
    (xs : ∀ i : TensorPosition (P.signature.totalArity o).inputs, A.val.obj.carrier i.1) :
    fixedObservationRead n R B o named (fun i => h.val.hom.onSort i.1 (xs i)) =
      fixedObservationRead n R A o named xs :=
  totalRead_map h.val.hom o (fixedObservationOutput n R A named)
    (fixedObservationOutput n R B named) (fixedObservationOutput_map n R h named) xs

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory TensorRealization NativeTensorObservation

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}
    (n : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    {data : TensorDomainStructure.Diagrams R K}

/-- The designated specified observation lands in the original fixed value module. -/
def fixedObservationOutput (A : FixedModels n R data) {s : P.signature.SortType} {r : K.SortType}
    (named : s = n.val.onSort r) : A.val.obj.carrier s = data.carrier r :=
  (congrArg A.val.obj.carrier named).trans (congrArg (diagramCarrierAt r).obj A.property)

/-- The specified primitive map uses the identity on the designated fixed value module. -/
theorem fixedObservationOutput_map {A B : FixedModels n R data} (h : A ⟶ B)
    {s : P.signature.SortType} {r : K.SortType} (named : s = n.val.onSort r)
    (x : A.val.obj.carrier s) :
    (eqToHom (fixedObservationOutput n R B named)).hom ((h.val.hom.val s).hom x) =
      (eqToHom (fixedObservationOutput n R A named)).hom x := by
  subst s
  have fixed := (NativeFixedReduct.homEquiv (fixedReduct n R) A B h).property
  have e := fixedCarrier_read (fixedReduct n R) (diagramCarrierAt r) A B fixed x
  rw [map_eqToHom_carrier, map_eqToHom_carrier] at e
  exact e

/-- Read the original total observation of the model with its specified domains intact. -/
def fixedObservationRead (A : FixedModels n R data) (o : P.signature.Total) {r : K.SortType}
    (named : (P.signature.totalArity o).output = n.val.onSort r)
    (xs : ∀ i : TensorPosition (P.signature.totalArity o).inputs, A.val.obj.carrier i.1) :
    data.carrier r :=
  totalRead A.val.obj.toTensorStructure o (fixedObservationOutput n R A named) xs

/-- The designated operation is preserved by every original specified fixed-model arrow. -/
theorem fixedObservationRead_map {A B : FixedModels n R data} (h : A ⟶ B)
    (o : P.signature.Total) {r : K.SortType}
    (named : (P.signature.totalArity o).output = n.val.onSort r)
    (xs : ∀ i : TensorPosition (P.signature.totalArity o).inputs, A.val.obj.carrier i.1) :
    fixedObservationRead n R B o named (fun i => (h.val.hom.val i.1).hom (xs i)) =
      fixedObservationRead n R A o named xs :=
  totalRead_map (TensorDomainStructure.forgetHom h.val.hom) o
    (fixedObservationOutput n R A named) (fixedObservationOutput n R B named)
    (fixedObservationOutput_map n R h named) xs

end SHIGURE.SemanticChanges.TensorTheory.Specified
