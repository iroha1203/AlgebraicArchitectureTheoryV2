import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingTotalCellReadout

/-! # Equality transport determines the whole pasted natural isomorphism -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout

open CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- An equality of whole functors induces equality transport at every object. -/
theorem isoHomTransport_eqToIso {F G : B ⥤ C} (p : F = G) : isoHomTransport (eqToIso p) := by
  intro X
  refine ⟨congrArg (fun L : B ⥤ C => L.obj X) p, ?_⟩
  rw [eqToIso.hom, eqToHom_app]

/-- The inverse component uses the inverse of the same object equality. -/
theorem isoHomTransport_symm {F G : B ⥤ C} {e : F ≅ G} (kept : isoHomTransport e) :
    isoHomTransport e.symm := by
  intro X
  obtain ⟨p, hp⟩ := kept X
  refine ⟨p.symm, ?_⟩
  change e.inv.app X = eqToHom p.symm
  apply (cancel_epi (e.hom.app X)).mp
  calc
    e.hom.app X ≫ e.inv.app X = 𝟙 _ := (e.app X).hom_inv_id
    _ = e.hom.app X ≫ eqToHom p.symm := by rw [hp, eqToHom_trans, eqToHom_refl]

/-- Precomposition reads the original equality component at the original input. -/
theorem isoHomTransport_whiskerLeft (L : A ⥤ B) {F G : B ⥤ C} {e : F ≅ G}
    (kept : isoHomTransport e) : isoHomTransport (Functor.isoWhiskerLeft L e) :=
  fun X => kept (L.obj X)

/-- Postcomposition sends each object equality through the original functor. -/
theorem isoHomTransport_whiskerRight {F G : B ⥤ C} {e : F ≅ G}
    (kept : isoHomTransport e) (R : C ⥤ D) :
    isoHomTransport (Functor.isoWhiskerRight e R) := by
  intro X
  obtain ⟨p, hp⟩ := kept X
  refine ⟨congrArg R.obj p, ?_⟩
  change R.map (e.hom.app X) = _
  rw [hp, eqToHom_map]

/-- Reparenthesizing three functors uses identity at each original object. -/
theorem isoHomTransport_associator (L : A ⥤ B) (M : B ⥤ C) (R : C ⥤ D) :
    isoHomTransport (Functor.associator L M R) := fun _ => ⟨rfl, rfl⟩

/-- The left unitor uses identity at each original object. -/
theorem isoHomTransport_leftUnitor (F : B ⥤ C) : isoHomTransport (Functor.leftUnitor F) :=
  fun _ => ⟨rfl, rfl⟩

/-- The right unitor uses identity at each original object. -/
theorem isoHomTransport_rightUnitor (F : B ⥤ C) : isoHomTransport (Functor.rightUnitor F) :=
  fun _ => ⟨rfl, rfl⟩

/-- Two pastings with the same endpoints and equality-transport components are equal as whole natural isomorphisms. -/
theorem isoHomTransport_unique {F G : B ⥤ C} {e f : F ≅ G}
    (he : isoHomTransport e) (hf : isoHomTransport f) : e = f := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  obtain ⟨p, hp⟩ := he X
  obtain ⟨q, hq⟩ := hf X
  exact hp.trans hq.symm

end SHIGURE.SemanticChanges.NativeCopyingTotalCellReadout
