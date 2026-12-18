import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorCycles

/-! # Naturality of cocycle representatives in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex
variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ} (F : C ⟶ D) (i : ℤ)

/-- Restrict the cochain map to cocycles. -/
def onCycles : Closed C i →ₗ[R] Closed D i :=
  ((F.f i).hom.comp (Closed C i).subtype).codRestrict _ fun x => by
    change D.d i (i+1) (F.f i x.val) = 0
    rw [← ModuleCat.comp_apply,F.comm,ModuleCat.comp_apply,
      show C.d i (i+1) x.val = 0 from x.property,map_zero]

/-- The induced homology map acts by applying the cochain map. -/
theorem project_map (x : Closed C i) :
    homologyMap F i (project C i x) = project D i (onCycles F i x) := by
  have h : cyclesMap F i (cycle C i x) = cycle D i (onCycles F i x) := by
    apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
    refine (ConcreteCategory.congr_hom (cyclesMap_i F i) (cycle C i x)).trans ?_
    change F.f i (C.iCycles i (cycle C i x)) = D.iCycles i (cycle D i (onCycles F i x))
    rw [cycle_val,cycle_val]
    rfl
  exact (ConcreteCategory.congr_hom (homologyπ_naturality F i) (cycle C i x)).trans
    (congrArg (fun z => D.homologyπ i z) h)

end SHIGURE.Milnor
