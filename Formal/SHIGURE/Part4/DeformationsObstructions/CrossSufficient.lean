import Formal.SHIGURE.Part4.DeformationsObstructions.CrossFlat
import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorModel
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulTor

/-!
# Sufficient conditions for a classical intersection (Theorem 12.9)

Each criterion applies to the same comparison with the quotient by I + J.
The regularity hypothesis uses the action on the second quotient directly.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor RingTheory.Sequence

universe u
variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- Either flat factor suffices, without interchanging the two resolutions. -/
theorem comparison_of_flat (h : Module.Flat R (R ⧸ I) ∨ Module.Flat R (R ⧸ J)) :
    QuasiIso (comparison I J) := by
  apply (comparison_iff I J).mpr
  rcases h with h | h
  · haveI : Module.Flat R (factor I) := h
    exact tor_flat_first _ _
  · haveI : Module.Flat R (factor J) := h
    exact tor_flat _ _

/-- A generating sequence regular on R and on R/J suffices by Lemma C.3.
Successive non-zero-divisors suffice even without properness. -/
theorem comparison_of_regular (rs : List R) (hI : I = Ideal.ofList rs)
    (hR : IsWeaklyRegular R rs) (hJ : IsWeaklyRegular (R ⧸ J) rs) :
    QuasiIso (comparison I J) := by
  subst I
  exact (comparison_iff _ _).mpr (Koszul.tor_vanish (factor J) rs hR hJ)

end SHIGURE.LawIntersection
