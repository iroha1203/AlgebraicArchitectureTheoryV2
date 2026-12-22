import Formal.SHIGURE.Part2.Families.AffineRealizations
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainModels
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainExtensionMaps

/-! # Functorial scalar extension in the flat and split modes

## Implementation notes

Theorem 22.2a(1) permits arbitrary domains at a flat coefficient map.
For an arbitrary map, restrict to the full subcategory defined by split
inclusions, without adding a retraction to an object. A chosen retraction
would impose extra preservation equations on comparisons. The written
Law calculation applies independently of either choice of coefficients.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure

variable {σ : Signature.{u}}

/-- The native split-mode category carries every comparison of the submodule diagrams. -/
abbrev SplitDiagrams (R : Type u) [CommRing R] (σ : Signature.{u}) :=
  (show ObjectProperty (Diagrams R σ) from Split).FullSubcategory

/-- Local splitting tests apply directly to the independently supplied membership tables. -/
def localSplit (R : Type u) [CommRing R] (σ : Signature.{u}) : ObjectProperty (Object R σ) :=
  fun A => (∀ r, (A.rel r).Split) ∧ ∀ p, (A.op p).domain.Split

/-- All locally split tables with all their graph comparisons. -/
abbrev SplitTables (R : Type u) [CommRing R] (σ : Signature.{u}) :=
  (localSplit R σ).FullSubcategory

/-- The splitting tests refer to the actual reconstructed submodules. -/
theorem localSplit_iff {R : Type u} [CommRing R] (A : Object R σ) :
    localSplit R σ A ↔ Split A.assemble := Iff.rfl

/-- The two inverse reconstructions of Theorem 22.2a(1) in split mode. -/
def splitIso (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Cat.of (SplitDiagrams R σ) ≅ Cat.of (SplitTables R σ) :=
  ReadingFunctor.restrictIso (A := Object.assembly R σ) (P := localSplit R σ) (Q := Split)
    localSplit_iff Object.read Object.assemble_read (Object.fullyFaithful R σ) Object.read_assemble

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The flat coefficient functor on unrestricted diagrams in Setting 10.1. -/
def flatChange (σ : Signature.{u}) [Module.Flat R S] : Diagrams R σ ⥤ Diagrams S σ where
  obj A := change S A (flat S A).2
  map {A B} := changeMap S (flat S A).2 (flat S B).2
  map_id A := changeMap_id S (flat S A).2
  map_comp {A B C} := changeMap_comp S (flat S A).2 (flat S B).2 (flat S C).2

/-- A change between full model categories needs only the preservation of
their object tests, in addition to the stated permission on partial domains. -/
def restrictChange (P : ObjectProperty (Diagrams R σ)) (Q : ObjectProperty (Diagrams S σ))
    (allows : ∀ A, P A → Allows S A)
    (closed : ∀ A h, Q (change S A (allows A h))) :
    P.FullSubcategory ⥤ Q.FullSubcategory where
  obj A := ⟨_, closed A.obj A.property⟩
  map {A B} f := ObjectProperty.homMk (changeMap S
    (allows A.obj A.property) (allows B.obj B.property) f.hom)
  map_id A := ObjectProperty.hom_ext _ (changeMap_id S (allows A.obj A.property))
  map_comp {A B C} f g := ObjectProperty.hom_ext _ (changeMap_comp S
    (allows A.obj A.property) (allows B.obj B.property) (allows C.obj C.property) f.hom g.hom)

/-- Split inclusions permit any coefficient algebra, and remain split. -/
def splitChange (σ : Signature.{u}) : SplitDiagrams R σ ⥤ SplitDiagrams S σ :=
  restrictChange R S (σ := σ) Split Split (fun _ h => (h.keeps S).2)
    (fun _ h => h.change S)

variable {k L : Type u} [CommRing k] [Algebra k R] [Algebra k S] [IsScalarTower k R S]
  (laws : L → TensorLaw k σ)

/-- The extension of an equation model is a model of the original Laws with
coefficients read along the composite homomorphism, at any allowed map. -/
theorem law_change (A : TensorDomainStructure.EquationModels R laws)
    (a : Allows S A.obj) (l : L) :
    ((laws l).mapScalars (algebraMap k S)).holds (change S A.obj a).toTensorStructure := by
  have h := tensorLaw_holds_baseChange (R := S) (A.property l)
  rw [RealizationFamilies.tensorLaw_mapScalars_comp, ← IsScalarTower.algebraMap_eq k R S] at h
  exact h

/-- On equation models the scalar map may depend on the coefficient mode.
The permission concerns each actual partial domain of each admitted diagram. -/
def lawChange (a : ∀ A : TensorDomainStructure.EquationModels R laws, Allows S A.obj) :
    TensorDomainStructure.EquationModels R laws ⥤ TensorDomainStructure.EquationModels S laws :=
  restrictChange R S (σ := σ)
    (fun A => ∀ l, ((laws l).mapScalars (algebraMap k R)).holds A.toTensorStructure)
    (fun A => ∀ l, ((laws l).mapScalars (algebraMap k S)).holds A.toTensorStructure)
    (fun A h => a ⟨A, h⟩)
    (fun A h => law_change R S laws ⟨A, h⟩ (a ⟨A, h⟩))

/-- Flatness discharges every permission in the Law model category automatically. -/
def flatLawChange [Module.Flat R S] :
    TensorDomainStructure.EquationModels R laws ⥤ TensorDomainStructure.EquationModels S laws :=
  lawChange R S laws fun A => (flat S A.obj).2

end SHIGURE.Reconstruction.TensorDomains.Extension
