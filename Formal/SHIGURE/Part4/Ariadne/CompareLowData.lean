import Formal.SHIGURE.Part4.Ariadne.FiberConeProjection
import Formal.SHIGURE.Part4.Ariadne.FiberInputMap

/-! # Cocycle representatives and the map on cohomology in Theorem 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open HomologicalComplex
variable (F : C ⟶ D) (i : ℕ)

/-- Restriction of the actual comparison to closed elements. -/
def onCycles : Cocycles C i →+ Cocycles D i :=
  ((F.f i).hom.comp (Cocycles C i).subtype).codRestrict _ fun x => by
    change D.d i (i+1) (F.f i x.val) = 0
    rw [square, show C.d i (i+1) x.val = 0 from x.property, map_zero]

/-- Applying the homology morphism is computed by the image cocycle. -/
theorem project_map (x : Cocycles C i) :
    homologyMap F i (project C i x) = project D i (onCycles F i x) := by
  have h : cyclesMap F i (cycle C i x) = cycle D i (onCycles F i x) := by
    apply (AddCommGrpCat.mono_iff_injective (D.iCycles i)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i F i) (cycle C i x)).trans ?_
    change F.f i (C.iCycles i (cycle C i x)) = D.iCycles i (cycle D i (onCycles F i x))
    rw [cycle_val, cycle_val]
    rfl
  exact (ConcreteCategory.congr_hom (homologyπ_naturality F i) (cycle C i x)).trans
    (congrArg (fun z => D.homologyπ i z) h)

/-- In degree zero there is a unique closed representative. -/
theorem project_injective (C : CochainComplex Ab.{u} ℕ) : Function.Injective (project C 0) := by
  intro x y h
  have e := (AddCommGrpCat.mono_iff_injective (C.homologyπ 0)).mp
    inferInstance (a₁ := cycle C 0 x) (a₂ := cycle C 0 y) h
  apply Subtype.ext
  rw [← cycle_val C 0 x, ← cycle_val C 0 y, e]

/-- A group isomorphism of the actual homology groups is equivalently
bijective on their underlying elements. -/
theorem iso_iff (f : C.homology i ⟶ D.homology i) :
    IsIso f ↔ Function.Bijective f := by
  constructor
  · intro hf
    exact ⟨(AddCommGrpCat.mono_iff_injective f).mp inferInstance,
      (AddCommGrpCat.epi_iff_surjective f).mp inferInstance⟩
  · intro hf
    letI := (AddCommGrpCat.mono_iff_injective f).mpr hf.1
    letI := (AddCommGrpCat.epi_iff_surjective f).mpr hf.2
    exact isIso_of_mono_of_epi f

end SHIGURE.Ariadne.Recovery
