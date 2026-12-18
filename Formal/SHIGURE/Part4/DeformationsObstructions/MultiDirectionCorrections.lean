import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionTriple

/-! # Matching corrections between presentations in Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι]
open scoped DualNumber
variable {κ : Type u} [Fintype κ] (U : Generators k A κ)
  (u v w : Tangent S) (a b d : Tangent U)
  (h : direction S u = direction U a) (j : direction S v = direction U b)
  (l : direction S w = direction U d)

include h j l

/-- The same intrinsic lower point determines a unique correction on
the second presentation. This does not require a choice of coordinate
change between the two polynomial rings. -/
theorem match_lower (c : Corrections S u v w) :
    ∃! e : Corrections U a b d, e.lower.point = c.lower.point := by
  have he := (lower_fiber S u v w c.lower.point).mp ⟨c,rfl⟩
  rw [h,j,l] at he
  obtain ⟨e,he⟩ := (lower_fiber U a b d c.lower.point).mpr he
  exact ⟨e,he,fun e' he' => lower_injective U a b d (he'.trans he.symm)⟩

/-- The choices correspond bijectively, preserving the entire Q₂-point. -/
def matchCorrections : Corrections S u v w ≃ Corrections U a b d where
  toFun c := (match_lower S U u v w a b d h j l c).choose
  invFun e := (match_lower U S a b d u v w h.symm j.symm l.symm e).choose
  left_inv c := by
    apply lower_injective S u v w
    exact ((match_lower U S a b d u v w h.symm j.symm l.symm _).choose_spec.1).trans
      (match_lower S U u v w a b d h j l c).choose_spec.1
  right_inv e := by
    apply lower_injective U a b d
    exact ((match_lower S U u v w a b d h j l _).choose_spec.1).trans
      (match_lower U S a b d u v w h.symm j.symm l.symm e).choose_spec.1

/-- The correspondence is characterized by equality of algebra maps. -/
theorem match_point (c : Corrections S u v w) :
    (matchCorrections S U u v w a b d h j l c).lower.point = c.lower.point :=
  (match_lower S U u v w a b d h j l c).choose_spec.1

end SHIGURE.Mixed
