import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # Degreewise coordinates for the middle term of (11.6)

## Implementation notes

The two local cochains in (11.6) are the values of the biproduct
projections. Using these projections gives a coordinate map for the
chosen categorical biproduct. Building a second complex of pairs
would require a separate comparison with the short complex.
-/

noncomputable section
namespace SHIGURE.Ariadne.Mayer
open CategoryTheory Limits
universe u
variable (C D : CochainComplex Ab.{u} ℕ) (n : ℕ)

/-- Identify the middle group of (11.6) with pairs of local cochains.
The biproduct identities give both inverses in every degree. -/
def coordinates : (C ⊞ D).X n ≃+ (C.X n × D.X n) where
  toFun x := (((biprod.fst : C ⊞ D ⟶ C).f n).hom x, ((biprod.snd : C ⊞ D ⟶ D).f n).hom x)
  invFun z := (biprod.inl : C ⟶ C ⊞ D).f n z.1 + (biprod.inr : D ⟶ C ⊞ D).f n z.2
  left_inv x := congrArg (fun t : C ⊞ D ⟶ C ⊞ D => t.f n x)
    (biprod.total (X := C) (Y := D))
  right_inv z := by
    refine Prod.ext ?_ ?_
    · refine (map_add ((biprod.fst : C ⊞ D ⟶ C).f n).hom _ _).trans ?_
      refine Eq.trans ?_ (add_zero z.1)
      exact congrArg₂ (· + ·)
        (congrArg (fun t : C ⟶ C => t.f n z.1) (biprod.inl_fst (X := C) (Y := D)))
        (congrArg (fun t : D ⟶ C => t.f n z.2) (biprod.inr_fst (X := C) (Y := D)))
    · refine (map_add ((biprod.snd : C ⊞ D ⟶ D).f n).hom _ _).trans ?_
      refine Eq.trans ?_ (zero_add z.2)
      exact congrArg₂ (· + ·)
        (congrArg (fun t : C ⟶ D => t.f n z.1) (biprod.inl_snd (X := C) (Y := D)))
        (congrArg (fun t : D ⟶ D => t.f n z.2) (biprod.inr_snd (X := C) (Y := D)))
  map_add' x y := Prod.ext (map_add ((biprod.fst : C ⊞ D ⟶ C).f n).hom x y)
    (map_add ((biprod.snd : C ⊞ D ⟶ D).f n).hom x y)

/-- Read the first local cochain in (11.6) through the native projection. -/
theorem coordinates_fst (x : (C ⊞ D).X n) :
    (coordinates C D n x).1 = (biprod.fst : C ⊞ D ⟶ C).f n x := rfl

/-- Read the second local cochain before the subtraction in (11.6). -/
theorem coordinates_snd (x : (C ⊞ D).X n) :
    (coordinates C D n x).2 = (biprod.snd : C ⊞ D ⟶ D).f n x := rfl

end SHIGURE.Ariadne.Mayer
