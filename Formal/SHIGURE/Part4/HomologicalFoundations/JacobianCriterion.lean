import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianDifferential
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianTensor
import Formal.SHIGURE.Part4.HomologicalFoundations.RegularQuotientCriterion

/-! # Jacobian injectivity and the ideal of equations (C.2) -/

namespace SHIGURE.RationalPoint
open TensorProduct IsLocalRing KaehlerDifferential
variable (k : Type*) [Field k] {P S : Type*} [CommRing P] [IsLocalRing P] [Algebra k P]
  [Algebra.FormallySmooth k P] [CommRing S] [IsLocalRing S] [Algebra k S] [Algebra P S]
  [IsScalarTower k P S]

/-- The map on the fibre kills an equation precisely when its linear
part in the ambient local ring vanishes. -/
theorem jacobian_zero_iff (h : Function.Surjective (algebraMap P S))
    (hr : Function.Bijective (algebraMap k (ResidueField S)))
    (x : RingHom.ker (algebraMap P S)) :
    cotangentComplexBaseChange k S P (ResidueField S)
      ((1 : ResidueField S) ⊗ₜ[P] x) = 0 ↔ x.val ∈ maximalIdeal P ^ 2 := by
  have he : algebraMap P (ResidueField S) = (residue S).comp (algebraMap P S) :=
    IsScalarTower.algebraMap_eq P S _
  have hs : Function.Surjective (algebraMap P (ResidueField S)) :=
    he.symm ▸ residue_surjective.comp h
  have hx : algebraMap P (ResidueField S) x.val = 0 := by
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp x.2, map_zero]
  rw [cotangentComplexBaseChange_tmul, one_smul]
  exact differential_zero_iff k hs hr x.val hx

/-- Injectivity on the fibre is exactly the intersection condition on
the kernel of the local presentation. -/
theorem jacobian_iff (h : Function.Surjective (algebraMap P S))
    (hr : Function.Bijective (algebraMap k (ResidueField S))) :
    Function.Injective (cotangentComplexBaseChange k S P (ResidueField S)) ↔
      RingHom.ker (algebraMap P S) ⊓ maximalIdeal P ^ 2 =
        maximalIdeal P * RingHom.ker (algebraMap P S) := by
  have hs : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S _]
    exact residue_surjective.comp h
  have hm : RingHom.ker (algebraMap P (ResidueField S)) = maximalIdeal P :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hs)
  rw [intersection_iff _ h, injective_iff_map_eq_zero]
  constructor
  · intro hi y hy
    let x : RingHom.ker (algebraMap P S) := ⟨y, hy.1⟩
    rw [← hm]
    exact (one_tmul_relation_zero hs x).mp (hi _ ((jacobian_zero_iff k h hr x).mpr hy.2))
  · intro hi z hz
    obtain ⟨x, rfl⟩ := exists_one_tmul hs z
    rw [one_tmul_relation_zero hs, hm]
    exact hi ⟨x.2, (jacobian_zero_iff k h hr x).mp hz⟩

/-- Lemma C.2 in a regular formally smooth ambient local algebra. -/
theorem formallySmooth_iff_regular [IsNoetherianRing P]
    [Module.Free P Ω[P⁄k]] [Module.Finite P Ω[P⁄k]]
    (h : Function.Surjective (algebraMap P S))
    (hr : Function.Bijective (algebraMap k (ResidueField S)))
    (hp : ↑(Module.finrank (ResidueField P) (CotangentSpace P)) = ringKrullDim P) :
    Algebra.FormallySmooth k S ↔
      ↑(Module.finrank (ResidueField S) (CotangentSpace S)) = ringKrullDim S := by
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField
    P h (IsNoetherian.noetherian _), jacobian_iff k h hr, regular_quotient_iff _ h hp]

end SHIGURE.RationalPoint
