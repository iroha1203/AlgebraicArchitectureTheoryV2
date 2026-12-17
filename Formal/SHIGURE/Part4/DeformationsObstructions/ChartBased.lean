import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData

/-! # Viewing the given extension over the fixed coefficient ring -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
variable {k S B R : Type u} [CommRing k] [CommRing S] [CommRing B] [CommRing R]
  [Algebra k S] [Algebra k B] [Algebra k R] (π : B →ₐ[k] R) (x : S →ₐ[k] B)
namespace Chart

/-- Equip the larger ring with the prescribed algebra structure and
the smaller one with its composite. -/
def based :
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    B →ₐ[S] R := by
  letI := x.toRingHom.toAlgebra
  letI := (π.comp x).toRingHom.toAlgebra
  exact { π.toRingHom with commutes' := fun _ => rfl }

/-- Restriction of scalars keeps the original map. -/
theorem based_restrict :
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    (based π x).restrictScalars k = π := rfl

/-- The change of base makes no change to the square-zero condition. -/
theorem based_kernel :
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    RingHom.ker (based π x) = RingHom.ker π := rfl

end Chart

end SHIGURE.AffineReduction
