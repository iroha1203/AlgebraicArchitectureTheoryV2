import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelAction
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentStage

/-!
# Absolute forms at the augmented algebra (C.1)

## Implementation notes

Resolving the identity tower uses the same polynomial stages and augmentations
as the standard resolution of A over k. Identity components therefore suffice
before normalization. To compare the two actions on forms without unfolding
their scalar towers, we evaluate both on tensors of exact differentials.
-/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open CategoryTheory
universe u
variable {k : Type u} [CommRing k]

/-- For an extension map over fixed rings, the action used for the towers
in C.1 agrees with the induced map on cotangent spaces. -/
private theorem onForms_eq_map {S : Type u} [CommRing S] [Algebra k S]
    {P Q : Algebra.Extension.{u} k S} (g : P.Hom Q) :
    onForms S (RingHom.id k) g.toRingHom g.toRingHom_algebraMap g.algebraMap_toRingHom =
      Algebra.Extension.CotangentSpace.map g := by
  apply forms_ext
  intro a x
  rw [onForms_tmul, Algebra.Extension.CotangentSpace.map_tmul]
  rfl

/-- The augmented end of the third resolution in the transitivity comparison
of C.1 gives the simplicial module defining the absolute cotangent complex. -/
def pointIso (A : CommAlgCat.{u} k) :
    (Third.forms A).obj (basePoint A) ≅ Cotangent.forms A :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j v
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply ModuleCat.hom_ext
    exact onForms_eq_map (Cotangent.operator A v.unop.toOrderHom))

end SHIGURE.Transitivity.Relabel
