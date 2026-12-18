import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFree

/-! # The free two-term chain model in cohomological degrees

Regrading API for Proposition 13.7(4). Use the embedding of
Appendix C.1 on the signed free presentation. This step works over
any commutative ring and is reused at the integral point.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra CategoryTheory CategoryTheory.Limits Dyadic
variable (R : Type u) [CommRing R]

/-- The relation module in cohomological degree minus one. -/
def relationsIso : (K R).X (-1) ≅ ModuleCat.of R (F R) :=
  (chain R).extendXIso ComplexShape.embeddingDownNat (i := 1) rfl

/-- The changes in degree zero. -/
def changesIso : (K R).X 0 ≅ ModuleCat.of R (F R) :=
  (chain R).extendXIso ComplexShape.embeddingDownNat (i := 0) rfl

/-- The signed differential in cohomological degrees. -/
theorem K_d :
    (K R).d (-1) 0 =
      (relationsIso R).hom ≫ ModuleCat.ofHom (-b R) ≫ (changesIso R).inv := by
  exact ((chain R).extend_d_eq ComplexShape.embeddingDownNat (i := 1) (j := 0) rfl rfl).trans
    (by rw [chain_d]; rfl)

/-- All other degrees are zero. -/
theorem K_zero (i : ℤ) (h : i ≠ -1) (k : i ≠ 0) : IsZero ((K R).X i) := by
  by_cases hi : 0 < i
  · apply (chain R).isZero_extend_X ComplexShape.embeddingDownNat
    intro n
    change -(n : ℤ) ≠ i
    omega
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -((n+2 : ℕ) : ℤ) := ⟨(-i-2).toNat,by omega⟩
  apply IsZero.of_iso _ ((chain R).extendXIso ComplexShape.embeddingDownNat (i := n+2) rfl)
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim (α := PUnit.{u+1}) _ _

end SHIGURE.Universal
