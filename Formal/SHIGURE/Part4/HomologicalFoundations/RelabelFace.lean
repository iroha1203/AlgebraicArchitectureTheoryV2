import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelVertex

/-!
# Vertical faces and the lifted extra degeneracy (C.1)

## Implementation notes

At horizontal stage `i`, the original vertical resolution is the polynomial
resolution of A over the corresponding stage of B. Naming its elements
need not preserve addition. In each degree `n` of the additional resolution
we use these names as labels for free substitution. This gives tower maps
to which the functor of absolute differentials applies.
-/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open CategoryTheory Third
open PolynomialResolution (name pull first_face evaluate_name second_face face_name)
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i : ℕ)

/-- A face of the original vertical resolution with the horizontal stage fixed. -/
def face {j : ℕ} (a : Fin (j+2)) : pair f i (j+2) ⟶ pair f i (j+1) :=
  pairMap f (OrderHom.id : Fin i →o Fin i) (SimplexCategory.δ a).toOrderHom

/-- The upper component of a vertical face acts by the original simplicial
operator, since the horizontal change of scalars is the identity. -/
theorem face_right {j : ℕ} (a : Fin (j+2)) (x : (pair f i (j+2)).Q) :
    (face f i a).right x = pull (target f i) (SimplexCategory.δ a).toOrderHom x := by
  change pull (target f i) (SimplexCategory.δ a).toOrderHom
    (horizontal f (OrderHom.id : Fin i →o Fin i) (j+2) x) = _
  rw [horizontal_id, RingHom.id_apply]

/-- Lift the extra degeneracy from sets by substituting the names of the
original labels. The iterated evaluation still gives the same element of A. -/
def extra (n j : ℕ) : layer (pair f i (j+1)) (n+1) ⟶ layer (pair f i (j+2)) (n+1) :=
  bySet _ _ (name (target f i) (j+1)) (Cotangent.augment_name (target f i) (j+1)) n

/-- The first vertical face evaluates the inserted name. This gives the
identity term of the contraction in every vertical degree. -/
theorem extra_face_zero (n j : ℕ) :
    extra f i n j ≫ lift (face f i (0 : Fin (j+2))) (n+1) = 𝟙 _ := by
  rw [lift_eq, extra, bySet_comp, ← bySet_id]
  apply bySet_congr
  intro x
  refine (face_right f i (0 : Fin (j+2)) (name (target f i) (j+1) x)).trans ?_
  rw [first_face]
  exact evaluate_name (target f i) (j+1) x

/-- In vertical degree zero the remaining face factors through the
augmentation and the lifted vertex section. -/
theorem extra_face_one (n : ℕ) :
    extra f i n 0 ≫ lift (face f i (1 : Fin 2)) (n+1) =
      lift (toPoint (pair f i 1)) (n+1) ≫ split f i n := by
  rw [lift_eq, lift_eq, extra, split, bySet_comp, bySet_comp]
  apply bySet_congr
  intro x
  exact (face_right f i (1 : Fin 2) (name (target f i) 1 x)).trans
    (second_face (target f i) x)

/-- In positive vertical degrees each noninitial face passes through
the extra degeneracy with its index lowered by one. -/
theorem extra_face_succ (n j : ℕ) (a : Fin (j+2)) :
    extra f i n (j+1) ≫ lift (face f i a.succ) (n+1) =
      lift (face f i a) (n+1) ≫ extra f i n j := by
  unfold extra
  rw [lift_eq, lift_eq, bySet_comp, bySet_comp]
  apply bySet_congr
  intro x
  exact (face_right f i a.succ (name (target f i) (j+2) x)).trans
    ((face_name (target f i) j a x).trans
      (congrArg (name (target f i) (j+1)) (face_right f i a x).symm))

end SHIGURE.Transitivity.Relabel
