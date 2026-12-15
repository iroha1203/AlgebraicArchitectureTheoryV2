import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleStage

/-! # Horizontal and vertical operators on the augmented double resolution (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)
  {i i' i'' j j' j'' : ℕ} (u : Fin i' →o Fin i) (v : Fin j' →o Fin j)

/-- Change of base in the upper resolution. -/
def horizontal (j : ℕ) : stage (target f i) j →+* stage (target f i') j :=
  vary (target f i) (target f i') (pull B u).toRingHom (RingHom.id A) j

/-- The fixed target receives a square with lower arrow the identity. -/
theorem target_square (x : stage B i) :
    RingHom.id A (algebraMap (stage B i) (target f i) x) =
      algebraMap (stage B i') (target f i') ((pull B u).toRingHom x) :=
  (firstAug_pull f u x).symm

/-- The horizontal action preserves the coefficient embedding. -/
theorem horizontal_base (j : ℕ) (x : stage B i) :
    horizontal f u j ((pair f i j).base x) = (pair f i' j).base (pull B u x) :=
  vary_algebraMap (target f i) (target f i') _ _ (target_square f u) j x

/-- Change of base and the vertical simplicial action commute. -/
theorem horizontal_pull (x : stage (target f i) j) :
    horizontal f u j' (pull (target f i) v x) =
      pull (target f i') v (horizontal f u j x) :=
  vary_pull (target f i) (target f i') _ _ (target_square f u) v x

/-- The upper map for a simultaneous change in both coordinates. -/
def upperMap : (pair f i j).Q →ₐ[k] (pair f i' j').Q :=
  { ((pull (target f i') v).toRingHom.comp (horizontal f u j)) with
    commutes' := fun x => by
      change pull (target f i') v (horizontal f u j ((pair f i j).base
        (algebraMap k (stage B i) x))) = _
      rw [horizontal_base, AlgHom.commutes]
      exact (pull (target f i') v).commutes _ }

/-- The pair of operators is a map of towers over A, even when
one of the target indices is an augmentation index. -/
def pairMap : pair f i j ⟶ pair f i' j' :=
  { left := pull B u
    right := upperMap f u v
    square := fun x => by
      change pull (target f i') v (horizontal f u j ((pair f i j).base x)) = _
      rw [horizontal_base]
      exact (pull (target f i') v).commutes _
    over := fun y =>
      (DFunLike.congr_fun (pull_empty (target f i') v) (horizontal f u j y)).trans
        (vary_augment (target f i) (target f i') _ _ (target_square f u) j y).symm }

end SHIGURE.Transitivity
