import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoLaws
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsEquivalence

/-!
# Local characterization of tensor domains (Theorem 10.3)

## Implementation notes

The pullback on presentations is the one for all total primitives. Only
on flat arrows does it restrict in general to the domain conditions.
For pairwise descent it suffices to impose those conditions on the
members of the cover. The comparison on arbitrary test schemes is made
in the ambient category and requires no nonflat pullback of subobjects.
-/

noncomputable section
namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u v
variable {X Y : Scheme.{u}} {sig : Signature.{u}}

/-- The designated symbol identifying the ordered input tensor. -/
abbrev identify (sig : Signature.{u}) (d : Slot sig) : (expanded sig).Total :=
  Sum.inr (Sum.inl d)

/-- The designated unary symbol presenting the submodule embedding. -/
abbrev includeDomain (sig : Signature.{u}) (d : Slot sig) : (expanded sig).Total :=
  Sum.inr (Sum.inr (Sum.inl d))

/-- Removing the reindexing and unit isomorphisms does not affect the
tests on the two primitive symbols. -/
theorem valid_iff (A : Presentation X sig) :
    valid sig X A ↔ ∀ d, IsIso (A.obj.total (identify sig d)) ∧
      Mono (A.obj.total (includeDomain sig d)) := by
  apply forall_congr'
  intro d
  unfold frame embed
  rw [isIso_iff_mono_and_epi, mono_comp_iff_of_isIso, epi_comp_iff_of_epi,
    mono_comp_iff_of_isIso, ← isIso_iff_mono_and_epi]

/-- Pullback of a total symbol preserves and reflects the monicity of
the pulled-back linear map, via its tensor input comparison. -/
theorem total_mono (f : Y ⟶ X) (A : Presentation X sig) (o : (expanded sig).Total) :
    Mono ((schemeStructurePullback f A).obj.total o) ↔
      Mono ((Scheme.Modules.pullback f).map (A.obj.total o)) :=
  mono_comp_iff_of_isIso
    (tensorModulesPullbackIso f A.obj.carrier A.property ((expanded sig).totalArity o).inputs).inv _

/-- Similarly for the epimorphism condition of the frame. -/
theorem total_epi (f : Y ⟶ X) (A : Presentation X sig) (o : (expanded sig).Total) :
    Epi ((schemeStructurePullback f A).obj.total o) ↔
      Epi ((Scheme.Modules.pullback f).map (A.obj.total o)) :=
  epi_comp_iff_of_epi
    (tensorModulesPullbackIso f A.obj.carrier A.property ((expanded sig).totalArity o).inputs).inv _

/-- A flat arrow preserves valid presentations of actual domains. -/
theorem valid_pullback (f : Y ⟶ X) [Flat f] (A : Presentation X sig) (h : valid sig X A) :
    valid sig Y (schemeStructurePullback f A) := by
  rw [valid_iff] at h ⊢
  intro d
  obtain ⟨hi, hm⟩ := h d
  constructor
  · rw [isIso_iff_mono_and_epi, total_mono, total_epi, ← isIso_iff_mono_and_epi]
    infer_instance
  · rw [total_mono]
    exact TensorMono.flat_mono f (tensorModules_isQuasiCoherent _ A.property _)
      (A.property _) (A.obj.total (includeDomain sig d))

/-- The actual flat restriction on models and all their morphisms. -/
def pull (sig : Signature.{u}) (f : Y ⟶ X) [Flat f] : TensorDomains.Model X sig ⥤ TensorDomains.Model Y sig :=
  (valid sig Y).lift ((valid sig X).ι ⋙ schemeStructurePullbackFunctor f)
    (fun A => valid_pullback f A.obj A.property)

/-- The restriction retains the original map at every sort. -/
theorem pull_map (f : Y ⟶ X) [Flat f] {A B : TensorDomains.Model X sig} (g : A ⟶ B) (s : Sorts sig) :
    ((pull sig f).map g).hom.hom.onSort s =
      (Scheme.Modules.pullback f).map (g.hom.hom.onSort s) := rfl

/-- Validity of a presentation is local on the original fppf family. -/
theorem valid_iff_cover (U : FppfCover.{u,v} X) (A : Presentation X sig) :
    valid sig X A ↔ ∀ i, valid sig (U.X i) (schemeStructurePullback (U.f i) A) := by
  constructor
  · intro h i
    letI : Flat (U.f i) := (U.map_prop i).1
    exact valid_pullback (U.f i) A h
  · intro h
    simp only [valid_iff, isIso_iff_mono_and_epi, total_mono, total_epi] at h
    rw [valid_iff]
    intro d
    rw [isIso_iff_mono_and_epi]
    have mono (o : (expanded sig).Total) := TensorMono.mono_iff U
      (tensorModules_isQuasiCoherent _ A.property _) (A.property _) (A.obj.total o)
    exact ⟨⟨(mono _).mpr (fun i => (h i d).1.1),
      epi_of_fppfModulePullbacks _ (tensorModules_isQuasiCoherent _ A.property _)
        (A.property _) U (fun i => (h i d).1.2)⟩, (mono _).mpr (fun i => (h i d).2)⟩

end SHIGURE.DomainCover
