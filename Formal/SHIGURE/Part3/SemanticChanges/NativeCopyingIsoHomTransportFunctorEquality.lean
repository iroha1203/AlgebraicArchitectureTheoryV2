import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingIsoHomTransportCoherence

/-! # Reconstruct the whole functor equality from a natural equality transport -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout

open CategoryTheory

/-- Naturality of the original equality components gives equality on every original morphism. -/
theorem isoHomTransport_exists_eqToIso {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} {e : F ≅ G} (transport : isoHomTransport e) :
    ∃ p : F = G, e = eqToIso p := by
  classical
  let obj (X : C) : F.obj X = G.obj X := (transport X).choose
  have component (X : C) : e.hom.app X = eqToHom (obj X) := (transport X).choose_spec
  have equal : F = G := by
    refine CategoryTheory.Functor.ext obj ?_
    intro X Y f
    have commutes := e.hom.naturality f
    rw [component X, component Y] at commutes
    calc
      F.map f = (F.map f ≫ eqToHom (obj Y)) ≫ eqToHom (obj Y).symm := by
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = eqToHom (obj X) ≫ G.map f ≫ eqToHom (obj Y).symm := by
        rw [commutes, Category.assoc]
  exact ⟨equal, isoHomTransport_unique transport (isoHomTransport_eqToIso equal)⟩

end SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout
