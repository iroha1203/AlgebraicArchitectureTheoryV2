import Formal.SHIGURE.Part4.HomologicalFoundations.RationalHeight
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Smooth.Local

/-! # Residue field at a local quotient of a rational point (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing
variable {k P S : Type*} [Field k] [CommRing P] [IsLocalRing P] [Algebra k P]
  [CommRing S] [IsLocalRing S] [Algebra k S] [Algebra P S] [IsScalarTower k P S]

/-- The residue field of any local quotient of a local algebra admitting a
k-point is k. Both residue maps on P have kernel the maximal ideal. -/
theorem residue_bijective (e : P →ₐ[k] k)
    (h : Function.Surjective (algebraMap P S)) :
    Function.Bijective (algebraMap k (ResidueField S)) := by
  have he : Function.Surjective e := fun a => ⟨algebraMap k P a, e.commutes a⟩
  have hs : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S _]
    exact residue_surjective.comp h
  have hm : RingHom.ker e = RingHom.ker (algebraMap P (ResidueField S)) :=
    (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective e he)).trans
      (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hs)).symm
  refine ⟨(algebraMap k (ResidueField S)).injective, fun b => ?_⟩
  obtain ⟨p, rfl⟩ := hs b
  refine ⟨e p, ?_⟩
  rw [IsScalarTower.algebraMap_apply k P (ResidueField S), ← sub_eq_zero,
    ← map_sub, ← RingHom.mem_ker, ← hm, RingHom.mem_ker, map_sub, e.commutes]
  exact sub_self _

/-- Evaluation at a point extends to the local ring there. -/
noncomputable def local_evaluation {ι : Type*} (x : ι → k) (A : Type*)
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial ι k) A]
    [IsScalarTower k (MvPolynomial ι k) A] [IsLocalization.AtPrime A (pointIdeal x)] :
    A →ₐ[k] k :=
  IsLocalization.liftAlgHom (f := MvPolynomial.aeval (R := k) x)
    (fun y : (pointIdeal x).primeCompl => isUnit_iff_ne_zero.mpr y.2)

end SHIGURE.RationalPoint
