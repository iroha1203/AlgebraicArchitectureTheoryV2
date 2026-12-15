import Formal.SHIGURE.Part4.HomologicalFoundations.GridBasic

/-! # Signed total differential on the finite diagonals (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] (K : Grid R)

/-- The total differential is horizontal plus the vertical step signed by
the horizontal degree. -/
def differential (n : ℕ) : K.diagonal (n+1) →ₗ[R] K.diagonal n where
  toFun x := ⟨fun i j => K.h i j (x.val (i+1) j) + (-1 : R)^i • K.v i j (x.val i (j+1)),
    fun i j hij => by
      dsimp only
      rw [x.property (i+1) j (by omega), x.property i (j+1) (by omega),
        map_zero, map_zero, smul_zero, add_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext i j
    change K.h i j (_ + _) + (-1 : R)^i • K.v i j (_ + _) = (_ + _) + (_ + _)
    rw [map_add, map_add, smul_add, add_add_add_comm]
  map_smul' a x := by
    apply Subtype.ext
    funext i j
    change K.h i j (a • _) + (-1 : R)^i • K.v i j (a • _) = a • (_ + _)
    rw [map_smul, map_smul, smul_comm, smul_add]

/-- Formula for one component of the differential. -/
theorem differential_apply (n : ℕ) (x : K.diagonal (n+1)) (i j : ℕ) :
    (K.differential n x).val i j =
      K.h i j (x.val (i+1) j) + (-1 : R)^i • K.v i j (x.val i (j+1)) := rfl

/-- The commuting square contributes twice with opposite signs. -/
theorem differential_sq (n : ℕ) (x : K.diagonal (n+2)) :
    K.differential n (K.differential (n+1) x) = 0 := by
  apply Subtype.ext
  funext i j
  simp only [differential_apply, map_add, map_smul, hh, vv, map_neg, hv, smul_zero, add_zero,
    zero_add, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  rfl

/-- The resulting nonnegative chain complex. -/
def total : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (K.diagonal n))
    (fun n => ModuleCat.ofHom (K.differential n))
    (fun n => ModuleCat.hom_ext (DFunLike.ext _ _ (K.differential_sq n)))

/-- Evaluate the differential of the realized chain complex. -/
theorem total_d (n : ℕ) :
    K.total.d (n+1) n = ModuleCat.ofHom (K.differential n) :=
  ChainComplex.of_d _ _ _ _

end SHIGURE.Transitivity.Grid
