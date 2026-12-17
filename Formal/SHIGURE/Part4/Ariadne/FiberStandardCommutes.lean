import Formal.SHIGURE.Part4.Ariadne.FiberStandardTerms

/-! # Differentials after removing the zero summands in Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery.Cone
open CategoryTheory CochainComplex
universe u

variable {C D : CochainComplex Ab.{u} ℕ}

/-- The three ranges of the extended differential give precisely the formulas
of Section 16.2, including the signed source term at minus one. -/
theorem collapse_d (F : C ⟶ D) (i : ℤ) (p : (extended D).X i × (extended C).X (i+1)) :
    collapse C D (i+1)
      ((extended D).d i (i+1) p.1 +
        (HomologicalComplex.extendMap F ComplexShape.embeddingUpNat).f (i+1) p.2,
        -(extended C).d (i+1) (i+1+1) p.2) =
      diff F i (collapse C D i p) := by
  match i with
  | .ofNat n =>
    change (readN D (n+1) ((extended D).d (.ofNat n) (.ofNat (n+1)) p.1 +
      (HomologicalComplex.extendMap F ComplexShape.embeddingUpNat).f (.ofNat (n+1)) p.2),
      readN C (n+2) (-(extended C).d (.ofNat (n+1)) (.ofNat (n+2)) p.2)) =
      positive F n (readN D n p.1, readN C (n+1) p.2)
    rw [map_add, readN_d, readN_map, map_neg, readN_d]
    rfl
  | .negSucc 0 =>
    change (readN D 0 ((extended D).d (-1) 0 p.1 +
      (HomologicalComplex.extendMap F ComplexShape.embeddingUpNat).f (.ofNat 0) p.2),
      readN C 1 (-(extended C).d (.ofNat 0) (.ofNat 1) p.2)) =
      bottom F (readN C 0 p.2)
    rw [negative D 0 p.1, map_zero, zero_add, readN_map, map_neg, readN_d]
    rfl
  | .negSucc (n+1) =>
    have e : p = 0 := Prod.ext (negative D (n+1) p.1) (negative C n p.2)
    subst p
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, add_zero, neg_zero, Prod.mk_zero_zero]

end SHIGURE.Ariadne.Recovery.Cone
