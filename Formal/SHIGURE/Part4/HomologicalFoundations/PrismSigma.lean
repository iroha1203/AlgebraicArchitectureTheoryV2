import Formal.SHIGURE.Part4.HomologicalFoundations.PrismBasic

/-!
# Degeneracies of the coefficient resolution in C.1

## Implementation notes

The coefficient ring in horizontal degree n is the (n+1)-st polynomial
stage. While a prism moves the variables, the ordinary degeneracies give
a prism from the identity to itself on coefficients. Keeping the maps
as ring homomorphisms allows sums of coefficients when variables merge.
The natural indices of `Step` avoid dependent casts in each prism identity.
We extend the indices by the last valid index and use the simplicial
identities only in their usual ranges.
-/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)

/-- Horizontal face on the coefficients of the double resolution in C.1. -/
def face (n i : ℕ) : stage B (n+2) →+* stage B (n+1) :=
  (pull B (SimplexCategory.δ (⟨min i (n+1), by omega⟩ : Fin (n+2))).toOrderHom).toRingHom

/-- Horizontal degeneracy used on coefficients while the variables move. -/
def deg (n i : ℕ) : stage B (n+1) →+* stage B (n+2) :=
  (pull B (SimplexCategory.σ (⟨min i n, by omega⟩ : Fin (n+1))).toOrderHom).toRingHom

/-- At an actual vertex, the face is pullback along its omission. -/
theorem face_eq (n i : ℕ) (hi : i ≤ n+1) :
    face B n i = (pull B (SimplexCategory.δ (⟨i, by omega⟩ : Fin (n+2))).toOrderHom).toRingHom :=
  congrArg (fun t : Fin (n+2) => (pull B (SimplexCategory.δ t).toOrderHom).toRingHom)
    (show (⟨min i (n+1), by omega⟩ : Fin (n+2)) = ⟨i, by omega⟩ from
      Fin.ext (Nat.min_eq_left hi))

/-- At an actual vertex, the degeneracy is pullback along the map identifying
the two copies of that vertex. -/
theorem deg_eq (n i : ℕ) (hi : i ≤ n) :
    deg B n i = (pull B (SimplexCategory.σ (⟨i, by omega⟩ : Fin (n+1))).toOrderHom).toRingHom :=
  congrArg (fun t : Fin (n+1) => (pull B (SimplexCategory.σ t).toOrderHom).toRingHom)
    (show (⟨min i n, by omega⟩ : Fin (n+1)) = ⟨i, by omega⟩ from
      Fin.ext (Nat.min_eq_left hi))

/-- The first face of the coefficient prism gives the identity. -/
theorem face_deg_start (n : ℕ) :
    (face B n 0).comp (deg B n 0) = RingHom.id (stage B (n+1)) := by
  rw [face_eq B n 0 (by omega), deg_eq B n 0 (by omega)]
  apply RingHom.ext
  intro x
  exact ConcreteCategory.congr_hom ((polynomial B).δ_comp_σ_self (i := (0 : Fin (n+1)))) x

/-- The last face of the coefficient prism gives the identity. -/
theorem face_deg_finish (n : ℕ) :
    (face B n (n+1)).comp (deg B n n) = RingHom.id (stage B (n+1)) := by
  rw [face_eq B n (n+1) le_rfl, deg_eq B n n le_rfl]
  apply RingHom.ext
  intro x
  exact ConcreteCategory.congr_hom ((polynomial B).δ_comp_σ_succ (i := Fin.last n)) x

/-- Adjacent pieces of the coefficient prism agree on their common face
because both composites are identities. -/
theorem face_deg_inner (n i : ℕ) (hi : i < n) :
    (face B n (i+1)).comp (deg B n i) = (face B n (i+1)).comp (deg B n (i+1)) := by
  rw [face_eq B n (i+1) (by omega), deg_eq B n i hi.le, deg_eq B n (i+1) hi]
  apply RingHom.ext
  intro x
  exact ConcreteCategory.congr_hom
    (((polynomial B).δ_comp_σ_succ (i := (⟨i, by omega⟩ : Fin (n+1)))).trans
      ((polynomial B).δ_comp_σ_self (i := (⟨i+1, by omega⟩ : Fin (n+1)))).symm) x

/-- Omitting an earlier vertex shifts the doubled vertex down by one. -/
theorem face_deg_low (n i j : ℕ) (hji : j ≤ i) (hi : i ≤ n) :
    (face B (n+1) j).comp (deg B (n+1) (i+1)) = (deg B n i).comp (face B n j) := by
  rw [face_eq B (n+1) j (by omega), deg_eq B (n+1) (i+1) (by omega),
    deg_eq B n i hi, face_eq B n j (by omega)]
  apply RingHom.ext
  intro x
  exact ConcreteCategory.congr_hom ((polynomial B).δ_comp_σ_of_le
    (i := (⟨j, by omega⟩ : Fin (n+2))) (j := (⟨i, by omega⟩ : Fin (n+1))) hji) x

/-- Doubling an earlier vertex shifts the omitted vertex up by one. -/
theorem face_deg_high (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    (face B (n+1) (j+2)).comp (deg B (n+1) i) = (deg B n i).comp (face B n (j+1)) := by
  rw [face_eq B (n+1) (j+2) (by omega), deg_eq B (n+1) i (by omega),
    deg_eq B n i (hij.trans hj), face_eq B n (j+1) (by omega)]
  apply RingHom.ext
  intro x
  exact ConcreteCategory.congr_hom ((polynomial B).δ_comp_σ_of_gt
    (i := (⟨j+1, by omega⟩ : Fin (n+2))) (j := (⟨i, by omega⟩ : Fin (n+1)))
    (Nat.lt_succ_of_le hij)) x

end SHIGURE.Transitivity.Prism
