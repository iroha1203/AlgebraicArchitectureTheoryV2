import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionLift

/-! # Descent of fixed trivializations in Theorem 10.6

## Implementation notes

The fixed object `T` is already given globally. Lifting the composite
`B.localIso ≪≫ α` by full faithfulness retains `T` as the target. Choosing
a second reconstruction of its restriction would introduce an extra
comparison with `T` in the compatibility equation of Definition 10.4.
-/

noncomputable section
namespace SHIGURE.Reconstruction.Lift
open CategoryTheory
universe u v w t
variable {A : Type u} [Category.{v} A] {D : Type w} [Category.{t} D] {R : A ⥤ D}
  {X Y : D} {T : A} (B : Lift R X) (C : Lift R Y) [R.Full] [R.Faithful]

/-- Recover the fixed identification in Theorem 10.6 by lifting both directions
of the local isomorphism along the fully faithful comparison. -/
def trivialization (α : X ≅ R.obj T) : B.obj ≅ T :=
  R.preimageIso (B.localIso ≪≫ α)

/-- The local formula for `trivialization` uses the specified identification of `B`. -/
theorem map_trivialization_hom (α : X ≅ R.obj T) :
    R.map (B.trivialization α).hom = B.localIso.hom ≫ α.hom :=
  R.map_preimage _

/-- Faithfulness determines the global trivialization in Theorem 10.6 from its local formula. -/
theorem trivialization_unique (α : X ≅ R.obj T) (e : B.obj ≅ T)
    (h : R.map e.hom = B.localIso.hom ≫ α.hom) : e = B.trivialization α :=
  Iso.ext (R.map_injective (h.trans (B.map_trivialization_hom α).symm))

/-- The compatibility equation of Definition 10.4 can be tested locally for any
descended arrow, since the comparison is faithful and the source identification cancels. -/
theorem descend_trivialization_iff (α : X ≅ R.obj T) (β : Y ≅ R.obj T) (f : X ⟶ Y) :
    B.descend C f ≫ (C.trivialization β).hom = (B.trivialization α).hom ↔
      f ≫ β.hom = α.hom := by
  rw [← R.map_injective_iff, R.map_comp, C.map_trivialization_hom, B.map_trivialization_hom,
    ← Category.assoc, B.comm C f, Category.assoc, cancel_epi]

end SHIGURE.Reconstruction.Lift
