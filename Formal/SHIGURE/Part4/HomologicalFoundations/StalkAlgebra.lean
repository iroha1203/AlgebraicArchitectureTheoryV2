import Formal.SHIGURE.Part4.HomologicalFoundations.StalkPresentation
import Formal.SHIGURE.Part4.HomologicalFoundations.JacobianPolynomial

/-! # Regularity of essentially finite type local algebras at rational points (C.2) -/

namespace SHIGURE.RationalPoint
open IsLocalRing

/-- The local criterion without a chosen presentation. Rationality is the
bijectivity of the structural map from the base to the residue field. -/
theorem essFiniteType_iff_regular (k S : Type*) [Field k] [CommRing S] [IsLocalRing S]
    [Algebra k S] [Algebra.EssFiniteType k S]
    (hr : Function.Bijective (algebraMap k (ResidueField S))) :
    Algebra.FormallySmooth k S ↔
      ↑(Module.finrank (ResidueField S) (CotangentSpace S)) = ringKrullDim S := by
  obtain ⟨σ, x, f, hf⟩ := exists_local_presentation k S hr
  letI := f.toAlgebra
  letI : IsScalarTower k (Localization.AtPrime (pointIdeal x)) S :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact polynomial_quotient_iff x (Localization.AtPrime (pointIdeal x)) (S := S) hf

end SHIGURE.RationalPoint
