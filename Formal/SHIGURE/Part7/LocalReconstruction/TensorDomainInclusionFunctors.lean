import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionModels
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionChange
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainQuotientModels

/-! # Coefficient functors on models of both kinds of Law

## Implementation notes

For Theorem 22.2a(1) the hypothesis on a map is conditional on a
two-element mode. It requires flatness precisely for the category of
unrestricted diagrams. A split diagram provides the needed injectivity
for every map. Preservation of the equations and of each membership
implication is proved separately in the two presentations.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions

open CategoryTheory TensorRealization TensorDomainStructure Extension

variable {k : Type u} [CommRing k] {σ : Signature.{u}} (P : Laws k σ) (m : Mode)
  (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] (a : m = .flat → Module.Flat R S)

/-- An identity coefficient change works in either category. -/
theorem identity (m : Mode) (R : Type u) [CommRing R] : m = .flat → Module.Flat R R :=
  fun _ => inferInstance

/-- Successive admissible maps give a direct admissible map, without
requiring a separate flatness input on the composite. -/
theorem composite {m : Mode} {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (b : m = .flat → Module.Flat R S) (c : m = .flat → Module.Flat S T) :
    m = .flat → Module.Flat R T := by
  intro e
  letI := b e
  letI := c e
  exact Module.Flat.trans R S T

omit [Algebra k S] [IsScalarTower k R S] in
include a in
/-- Derive the monomorphism tests from the mode of the given model. -/
theorem keeps {A : Diagrams R σ} (h : valid P m R A) : Keeps S A := by
  cases m with
  | flat =>
    letI := a rfl
    exact flat S A
  | split => exact (h.1 rfl).keeps S

/-- Change the native objects and all comparison maps. -/
def tensor : Models P m R ⥤ Models P m S :=
  restrictChange R S (valid P m R) (valid P m S)
    (fun _ h => (keeps P m R S a h).2)
    (fun A h => ⟨fun e => Split.change S (h.1 e),
      law_change R S P.equation ⟨A, h.2.1⟩ (keeps P m R S a h).2,
      fun i => Holds.change S (h.2.2 i) (keeps P m R S a h).2⟩)

/-- Local scalar change on all primitive membership and value data. -/
def tables : Tables P m R ⥤ Tables P m S :=
  ReadingTransport.transport (modelIso P m R) (modelIso P m S) (tensor P m R S a)

/-- The coefficient square commutes for both reconstruction functors. -/
theorem squares :
    reading P m R ⋙ tables P m R S a = tensor P m R S a ⋙ reading P m S ∧
    tables P m R S a ⋙ assembly P m S = assembly P m R ⋙ tensor P m R S a :=
  ⟨ReadingTransport.reading (modelIso P m R) (modelIso P m S) _,
    ReadingTransport.assembly (modelIso P m R) (modelIso P m S) _⟩

/-- The quotient by the three classes of module relations with the actual
images of all named submodules and the transported partial values. -/
def quotientModel (A : Models P m R) : Models P m S :=
  ⟨presented S A.obj (keeps P m R S a A.property).2, fun e => Split.presented S (A.property.1 e),
    presented_laws P.equation R S ⟨A.obj, A.property.2.1⟩ (keeps P m R S a A.property).2,
    fun i => Holds.presented S (A.property.2.2 i) (keeps P m R S a A.property).2⟩

/-- An isomorphism on the diagrams, with both families of Laws already verified. -/
private def quotientAt (A : Models P m R) :
    (tensor P m R S a).obj A ≅ quotientModel P m R S a A :=
  ObjectProperty.isoMk _ (quotientIso S A.obj (keeps P m R S a A.property).2).symm

/-- The quotient functor on native Law models. -/
def quotient : Models P m R ⥤ Models P m S :=
  (tensor P m R S a).copyObj (quotientModel P m R S a) (quotientAt P m R S a)

/-- The graph-induced quotient maps agree on every generator. -/
theorem quotient_point {A B : Models P m R} (f : A ⟶ B) (s : σ.SortType)
    (x : A.obj.carrier s) :
    (((quotient P m R S a).map f).hom.val s).hom
      (PresentedExtension.point R S (A.obj.carrier s) x) =
        PresentedExtension.point R S (B.obj.carrier s) ((f.hom.val s).hom x) :=
  presentedMap_point S (keeps P m R S a A.property).2 (keeps P m R S a B.property).2 f.hom s x

/-- The comparison with tensor product on diagrams. -/
def native : quotient P m R S a ≅ tensor P m R S a :=
  ((tensor P m R S a).isoCopyObj (quotientModel P m R S a) (quotientAt P m R S a)).symm

/-- Read the quotient construction on every local Law model. -/
def presentedTables : Tables P m R ⥤ Tables P m S :=
  ReadingTransport.transport (modelIso P m R) (modelIso P m S) (quotient P m R S a)

/-- The quotient commutes with reading and assembly, including arrows. -/
theorem quotient_squares :
    reading P m R ⋙ presentedTables P m R S a = quotient P m R S a ⋙ reading P m S ∧
    presentedTables P m R S a ⋙ assembly P m S = assembly P m R ⋙ quotient P m R S a :=
  ⟨ReadingTransport.reading (modelIso P m R) (modelIso P m S) _,
    ReadingTransport.assembly (modelIso P m R) (modelIso P m S) _⟩

/-- Local natural isomorphism, including all noninvertible comparisons. -/
def comparison : presentedTables P m R S a ≅ tables P m R S a :=
  ReadingTransport.cell (modelIso P m R) (modelIso P m S) (native P m R S a)

end SHIGURE.Reconstruction.TensorDomains.Inclusions
