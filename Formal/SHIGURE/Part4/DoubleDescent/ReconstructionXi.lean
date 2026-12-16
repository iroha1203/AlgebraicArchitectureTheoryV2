import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionLift

/-! # The comparison of reconstructions in Theorem 10.6

## Implementation notes

Full faithfulness of the iterated comparison recovers arrows in both
directions. Descending the identity of the common local data builds the
specified identifications into each arrow. An arbitrary isomorphism of
the two global objects could change those identifications. Keeping the
four lifts in the naturality square independent lets us compare any
two orders without choosing a global inverse functor.
-/

noncomputable section
namespace SHIGURE.Reconstruction.Lift
open CategoryTheory
universe u v w t
variable {A : Type u} [Category.{v} A] {D : Type w} [Category.{t} D] {R : A ⥤ D}
  [R.Full] [R.Faithful] {X Y : D} (B C : Lift R X)

/-- For the inverse laws of `xi`, faithfulness detects the local round trip. -/
private theorem descend_id_comp :
    B.descend C (𝟙 X) ≫ C.descend B (𝟙 X) = 𝟙 B.obj := by
  apply R.map_injective
  apply (cancel_mono B.localIso.hom).mp
  rw [R.map_comp, Category.assoc, C.comm B, Category.comp_id, B.comm C,
    Category.comp_id, R.map_id, Category.id_comp]

/-- Theorem 10.6 compares two reconstructions by lifting the local identity
in both directions along the fully faithful comparison. -/
@[simps]
def xi : B.obj ≅ C.obj where
  hom := B.descend C (𝟙 X)
  inv := C.descend B (𝟙 X)
  hom_inv_id := B.descend_id_comp C
  inv_hom_id := C.descend_id_comp B

/-- The local formula for `xi` in Theorem 10.6, expressed in the chosen identifications. -/
theorem xi_formula :
    R.map (B.xi C).hom = B.localIso.hom ≫ C.localIso.inv := by
  rw [xi_hom, B.formula C, Category.id_comp]

/-- The identification triangle for `xi` also applies to fixed trivializations. -/
theorem xi_comm : R.map (B.xi C).hom ≫ C.localIso.hom = B.localIso.hom := by
  rw [xi_hom, B.comm C, Category.comp_id]

/-- Faithfulness forces every arrow preserving the identifications to be the arrow of `xi`. -/
theorem xi_unique (g : B.obj ⟶ C.obj)
    (h : R.map g ≫ C.localIso.hom = B.localIso.hom) : g = (B.xi C).hom := by
  rw [xi_hom]
  exact B.unique C g (h.trans (Category.comp_id _).symm)

/-- Theorem 10.6 gives a unique isomorphism relative to the two specified identifications. -/
theorem existsUnique_xi :
    ∃! e : B.obj ≅ C.obj, R.map e.hom ≫ C.localIso.hom = B.localIso.hom :=
  ⟨B.xi C, B.xi_comm C, fun e h => Iso.ext (B.xi_unique C e.hom h)⟩

/-- Naturality in Theorem 10.6 for every local arrow, by faithfulness of the comparison. -/
theorem xi_naturality (B' C' : Lift R Y) (f : X ⟶ Y) :
    B.descend B' f ≫ (B'.xi C').hom = (B.xi C).hom ≫ C.descend C' f := by
  apply R.map_injective
  apply (cancel_mono C'.localIso.hom).mp
  rw [R.map_comp, R.map_comp, Category.assoc, B'.xi_comm C', B.comm B',
    Category.assoc, C.comm C', ← Category.assoc, B.xi_comm C]

/-- The composition law of §10.3 follows from uniqueness with the same local data. -/
theorem xi_trans (E : Lift R X) : B.xi C ≪≫ C.xi E = B.xi E := by
  apply Iso.ext
  rw [Iso.trans_hom]
  apply B.xi_unique E
  rw [R.map_comp, Category.assoc, C.xi_comm E, B.xi_comm C]

end SHIGURE.Reconstruction.Lift
