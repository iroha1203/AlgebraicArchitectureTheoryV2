import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
import Formal.SHIGURE.Part2.Recovery.Models

/-! # Copying models and state maps for parameterized operations with observations -/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingProjectionExamples
open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying

/-- The state carrier varies while parameter and value carriers are fixed. -/
inductive SortName : Type u where
  | state
  | parameter
  | value

/-- Binary parameterized operations and a separately typed read quantity. -/
def signature (E : Type u) : Signature.{u} where
  SortType := SortName
  Total := E
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PUnit
  totalArity _ := ⟨[.state, .parameter], .state⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[.state], .value⟩

/-- These concrete examples impose exactly their displayed primitive data. -/
def theory (E : Type u) : Theory.{u} := ⟨signature E, PEmpty, fun n => nomatch n⟩

/-- Independent state, fixed parameter and fixed observed-value carriers. -/
def carriers (X P O : Type u) : SortName.{u} → Type u
  | .state => X
  | .parameter => P
  | .value => O

/-- The actual Part I structure of a parameterized state system with readout. -/
def realization {E X P O : Type u} (step : E → X → P → X) (read : X → O) :
    Structure (signature E) where
  carrier := carriers X P O
  total e xs := step e xs.head xs.tail.head
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity _ xs := read xs.head

/-- Every displayed realization is an actual model of the empty Law family. -/
def model {E X P O : Type u} (step : E → X → P → X) (read : X → O) : Model (theory E) :=
  ⟨realization step read, fun n => nomatch n⟩

/-- The original state function together with the two fixed-sort identities. -/
def carrierMaps {X Y P O : Type u} (p : X → Y) :
    ∀ s, carriers X P O s → carriers Y P O s
  | .state => p
  | .parameter => id
  | .value => id

variable {E X Y P O : Type u}
variable (sourceStep : E → X → P → X) (sourceRead : X → O)
  (targetStep : E → Y → P → Y) (targetRead : Y → O) (p : X → Y)

/-- The primitive squares construct a Part I arrow with the original state map. -/
def nativeMap
    (step : ∀ e x a, p (sourceStep e x a) = targetStep e (p x) a)
    (read : ∀ x, targetRead (p x) = sourceRead x) :
    StructureMap (realization sourceStep sourceRead) (realization targetStep targetRead) where
  onSort := carrierMaps p
  total_comm e xs := step e xs.head xs.tail.head
  relation_mem r := nomatch r
  partial_mem q := nomatch q
  partial_comm q := nomatch q
  quantity_comm _ xs := (read xs.head).symm

/-- The native model arrow carries the same state, parameter and value functions. -/
def nativeModelMap
    (step : ∀ e x a, p (sourceStep e x a) = targetStep e (p x) a)
    (read : ∀ x, targetRead (p x) = sourceRead x) :
    model sourceStep sourceRead ⟶ model targetStep targetRead :=
  ObjectProperty.homMk (nativeMap sourceStep sourceRead targetStep targetRead p step read)

/-- Realize either independently specified endpoint over the chosen base scheme. -/
def endpoint {E X P O : Type u} (B : Scheme.{u})
    (step : E → X → P → X) (read : X → O) : CopyingTheory.Models (theory E) B :=
  ⟨constantStructure B (realization step read),
    isZariskiSplit_constant (theory E) (model step read), fun n => nomatch n⟩

/-- Equality transport on models is equality transport on every carrier sheaf. -/
private theorem eqToHom_onSort {T : Theory.{u}} {B : Scheme.{u}}
    {A A' : CopyingTheory.Models T B} (e : A = A') (s) :
    (eqToHom e).hom.onSort s = eqToHom (congrArg (fun M => M.obj.carrier s) e) := by
  cases e
  rfl

/-- The identity interpretation leaves the entire copying endpoint unchanged. -/
theorem identityTarget {T : Theory.{u}} {B : Scheme.{u}} (M : CopyingTheory.Models T B) :
    (CopyingTheory.pullback (Interpretation.identity T) B).obj M = M :=
  congrArg (fun F : CopyingTheory.Models T B ⥤ CopyingTheory.Models T B => F.obj M)
    (CopyingTheory.pullback_identity B)

/-- The independently given state function defines the original raw sheaf maps. -/
def rawMaps (B : Scheme.{u}) : CopyingTheory.CarrierMaps (Interpretation.identity (theory E))
    (endpoint B sourceStep sourceRead) (endpoint B targetStep targetRead) :=
  fun s => constantCarrierMap B (carrierMaps p s)

/-- The native primitive squares yield an arrow of the actual copying model category. -/
def copyingArrow (B : Scheme.{u})
    (step : ∀ e x a, p (sourceStep e x a) = targetStep e (p x) a)
    (read : ∀ x, targetRead (p x) = sourceRead x) :
    endpoint B sourceStep sourceRead ⟶
      (CopyingTheory.pullback (Interpretation.identity (theory E)) B).obj
        (endpoint B targetStep targetRead) :=
  (ObjectProperty.homMk
    (constantStructureMap B (nativeMap sourceStep sourceRead targetStep targetRead p step read)) :
      endpoint B sourceStep sourceRead ⟶ endpoint B targetStep targetRead) ≫
    eqToHom (identityTarget (endpoint B targetStep targetRead)).symm

/-- All carrier sheaf maps, including both fixed sorts, are the original raw maps. -/
theorem copyingArrow_onSort (B : Scheme.{u})
    (step : ∀ e x a, p (sourceStep e x a) = targetStep e (p x) a)
    (read : ∀ x, targetRead (p x) = sourceRead x) (s) :
    (copyingArrow sourceStep sourceRead targetStep targetRead p B step read).hom.onSort s =
      rawMaps sourceStep sourceRead targetStep targetRead p B s := by
  change (constantStructureMap B (nativeMap sourceStep sourceRead targetStep targetRead p step read)).onSort s ≫
    (eqToHom (identityTarget (endpoint B targetStep targetRead)).symm).hom.onSort s = _
  simp only [eqToHom_onSort, eqToHom_refl]
  rfl

/-- The independently defined raw maps satisfy the actual translated primitive equations. -/
theorem rawMaps_preserves (B : Scheme.{u})
    (step : ∀ e x a, p (sourceStep e x a) = targetStep e (p x) a)
    (read : ∀ x, targetRead (p x) = sourceRead x) :
    CopyingTheory.TranslatedPreserves (Interpretation.identity (theory E))
      (endpoint B sourceStep sourceRead) (endpoint B targetStep targetRead)
      (rawMaps sourceStep sourceRead targetStep targetRead p B) := by
  have h := (CopyingTheory.PrimitiveModelMap.ofModelHom
    (copyingArrow sourceStep sourceRead targetStep targetRead p B step read)).property
  have eq : (copyingArrow sourceStep sourceRead targetStep targetRead p B step read).hom.onSort =
      rawMaps sourceStep sourceRead targetStep targetRead p B :=
    funext (copyingArrow_onSort sourceStep sourceRead targetStep targetRead p B step read)
  exact eq ▸ h

/-- On every native section the raw comparison acts by the original carrier function. -/
theorem rawMaps_native (B : Scheme.{u}) (U : Over B) (s) (x : carriers X P O s) :
    ((rawMaps sourceStep sourceRead targetStep targetRead p B s).val.app (op U))
      (nativeState B U x) = nativeState B U (carrierMaps p s x) := rfl

end SHIGURE.SemanticChanges.CopyingProjectionExamples
