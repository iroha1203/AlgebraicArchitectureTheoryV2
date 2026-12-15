import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Koszul complexes by iterated cones (Appendix C.3)

Implementation notes. Record adjacent differentials and a degree-zero
coordinate isomorphism. Keeping these coordinates through the recursion
lets us compute the image in degree zero without transports in a quotient.
The public complex is a mathlib chain complex.
-/

noncomputable section
namespace SHIGURE.Koszul
open CategoryTheory

universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- A nonnegative chain with chosen coordinates in degree zero for the
iterated mapping cones of Lemma C.3. -/
structure Chain where
  /-- Module in homological degree n (cohomological degree -n). -/
  X : ℕ → ModuleCat.{u} R
  /-- Adjacent differential lowering the degree. -/
  d : ∀ n, X (n+1) →ₗ[R] X n
  /-- Consecutive differentials compose to zero. -/
  sq : ∀ n x, d n (d (n+1) x) = 0
  /-- Identify the bottom term with the coefficients. -/
  bottom : X 0 ≃ₗ[R] M

namespace Chain
variable {M} (K : Chain M)

/-- Realization in mathlib chain complexes. -/
def complex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of K.X (fun n => ModuleCat.ofHom (K.d n))
    (fun n => ModuleCat.hom_ext (DFunLike.ext _ _ (K.sq n)))

/-- Read the differential of the chain in the original coordinates. -/
theorem complex_d (n : ℕ) : K.complex.d (n+1) n = ModuleCat.ofHom (K.d n) :=
  ChainComplex.of_d _ _ _ _

/-- The graded module of the mapping cone on scalar multiplication. -/
def coneX : ℕ → ModuleCat.{u} R
  | 0 => K.X 0
  | n+1 => ModuleCat.of R (K.X (n+1) × K.X n)

/-- The cone differential, with the negative sign on the shifted copy. -/
def coneD (r : R) : ∀ n, K.coneX (n+1) →ₗ[R] K.coneX n
  | 0 => (K.d 0).coprod (r • LinearMap.id)
  | n+1 => ((K.d (n+1)).coprod (r • LinearMap.id)).prod
      (-(K.d n).comp (LinearMap.snd _ _ _))

/-- Formula at the bottom of the cone. -/
theorem coneD_zero (r : R) (x : K.X 1) (y : K.X 0) :
    K.coneD r 0 (x, y) = K.d 0 x + r • y := rfl

/-- Formula at positive degrees of the cone. -/
theorem coneD_succ (r : R) (n : ℕ) (x : K.X (n+2)) (y : K.X (n+1)) :
    K.coneD r (n+1) (x, y) = (K.d (n+1) x + r • y, -K.d n y) := rfl

/-- The two occurrences of multiplication cancel in the square. -/
theorem coneD_sq (r : R) (n : ℕ) (z : K.coneX (n+2)) :
    K.coneD r n (K.coneD r (n+1) z) = 0 := by
  cases n with
  | zero =>
    obtain ⟨x, y⟩ := z
    rw [coneD_succ, coneD_zero, map_add, K.sq, map_smul, zero_add, smul_neg, add_neg_cancel]
  | succ n =>
    obtain ⟨x, y⟩ := z
    rw [coneD_succ, coneD_succ, map_add, K.sq, map_smul, zero_add, smul_neg, add_neg_cancel,
      map_neg, K.sq, neg_zero, neg_zero]
    rfl

/-- Cone of scalar multiplication, the inductive step in C.3. -/
def cone (r : R) : Chain M :=
  ⟨K.coneX, K.coneD r, K.coneD_sq r, K.bottom⟩

/-- The Koszul complex of the empty sequence has only the bottom term. -/
def start (M : ModuleCat.{u} R) : Chain M where
  X := fun n => match n with
    | 0 => M
    | _+1 => ModuleCat.of R PUnit.{u+1}
  d := fun _ => 0
  sq := by intros; rfl
  bottom := LinearEquiv.refl R M

end Chain

/-- C.3 with coefficients M, adding the last element by its multiplication cone. -/
def koszul (rs : List R) : Chain M := rs.foldl Chain.cone (Chain.start M)

/-- Recurrence for adjoining a final element. -/
theorem koszul_append (rs : List R) (r : R) :
    koszul M (rs ++ [r]) = (koszul M rs).cone r := by
  rw [koszul, List.foldl_append]
  rfl

end SHIGURE.Koszul
