import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleTower
import Formal.SHIGURE.Part4.HomologicalFoundations.VaryAction
import Formal.SHIGURE.Part4.HomologicalFoundations.VaryFunctor

/-! # Resolving B over k and A over each polynomial stage of B (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The map from the i-th stage to A. Index zero is the augmentation
level and recovers the actual map B → A. -/
def firstAug (i : ℕ) : stage B i →ₐ[k] A := f.comp (pull B (empty i))

/-- A as an algebra over the i-th stage of the resolution of B. -/
def target (i : ℕ) : CommAlgCat.{u} (stage B i) :=
  letI := (firstAug f i).toAlgebra
  CommAlgCat.of (stage B i) A

/-- The horizontal maps on the first level respect the map to A. -/
theorem firstAug_pull {i i' : ℕ} (u : Fin i' →o Fin i) (x : stage B i) :
    firstAug f i' (pull B u x) = firstAug f i x :=
  congrArg f (DFunLike.congr_fun (pull_empty B u) x)

/-- The algebra at bidegree (i,j), considered over k. -/
def upper (i j : ℕ) : CommAlgCat.{u} k :=
  letI := ((algebraMap (stage B i) (stage (target f i) j)).comp
    (algebraMap k (stage B i))).toAlgebra
  CommAlgCat.of k (stage (target f i) j)

/-- At every stage, both algebras and the two structure maps are
explicit. Indices zero allow both augmented edges. -/
def pair (i j : ℕ) : Tower A where
  P := stage B i
  Q := upper f i j
  base := { algebraMap (stage B i) (stage (target f i) j) with commutes' := fun _ => rfl }
  aug := { (pull (target f i) (empty j)).toRingHom with
    commutes' := fun x =>
      ((pull (target f i) (empty j)).commutes (algebraMap k (stage B i) x)).trans
        ((firstAug f i).commutes x) }

/-- The upper augmentation extends the lower one. -/
theorem pair_aug (i j : ℕ) (x : stage B i) :
    (pair f i j).aug ((pair f i j).base x) = firstAug f i x :=
  (pull (target f i) (empty j)).commutes x

end SHIGURE.Transitivity
