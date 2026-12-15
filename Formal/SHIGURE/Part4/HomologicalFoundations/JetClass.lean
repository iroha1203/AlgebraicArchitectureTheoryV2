import Formal.SHIGURE.Part4.HomologicalFoundations.JetResidual
import Formal.SHIGURE.Part4.HomologicalFoundations.SquarePoint

/-!
# The specified obstructions of Example 12.3

Implementation notes. The reduced point is the identity in the quadratic
case and reduction in the cubic case. Evaluate the obstruction from
Theorem 12.2 at those very points. Nonvanishing requires a nonzero base.
-/

noncomputable section
namespace SHIGURE.Jet
open Polynomial Algebra SquareZero
universe u
variable (k : Type u) [CommRing k]

/-- Every scalar gives a possible correction, and the scalar is unique. -/
theorem lift_unique (y : RingAt k 3) (hy : reduce k y = eps k 2) :
    ∃! c : k, y = eps k 3 + algebraMap k (RingAt k 3) c * eps k 3 ^ 2 := by
  obtain ⟨c, hc⟩ := (lift_iff k y).mp hy
  exact ⟨c, hc, fun b hb => top_injective k 2 (add_left_cancel (hb.symm.trans hc))⟩

/-- Any quadratic lift would kill the square independently of the choice
of representative. Thus a lift can exist only over the zero ring. -/
theorem square_lift_iff :
    (∃ g : RingAt k 2 →ₐ[k] RingAt k 3, (reduce k).comp g = AlgHom.id k _) ↔
      Subsingleton k := by
  constructor
  · rintro ⟨g, hg⟩
    by_contra hn
    letI : Nontrivial k := not_subsingleton_iff_nontrivial.mp hn
    have h : reduce k (g (eps k 2)) = eps k 2 := DFunLike.congr_fun hg _
    exact eps_square_ne k (by rw [← lift_square k h, ← map_pow, eps_pow, map_zero])
  · intro hs
    letI := hs
    haveI : Subsingleton (RingAt k 3) := Module.subsingleton k _
    haveI : Subsingleton (RingAt k 2) := Module.subsingleton k _
    exact ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) 0 (Subsingleton.elim _ _),
      AlgHom.ext fun _ => Subsingleton.elim _ _⟩

/-- Every lift of the parameter in the cubic case gives a point over the
extension ring. -/
def cubicLift (y : RingAt k 3) (hy : reduce k y = eps k 2) :
    RingAt k 3 →ₐ[k] RingAt k 3 :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) y (by
    rw [eval₂_pow, eval₂_X]
    exact lift_cube k hy)

/-- The chosen parameter is the image of the cubic coordinate. -/
theorem cubicLift_eps (y : RingAt k 3) (hy : reduce k y = eps k 2) :
    cubicLift k y hy (eps k 3) = y :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Every such point reduces to the one specified in Example 12.3. -/
theorem reduce_cubicLift (y : RingAt k 3) (hy : reduce k y = eps k 2) :
    (reduce k).comp (cubicLift k y hy) = reduce k := by
  apply AdjoinRoot.algHom_ext
  change reduce k (cubicLift k y hy (eps k 3)) = reduce k (eps k 3)
  rw [cubicLift_eps, hy, reduce_eps]

/-- All scheme-point lifts in the cubic case are parametrized by the
unique coefficient of ε². The parametrization uses the original ring maps. -/
def cubicEquiv : k ≃ {g : RingAt k 3 →ₐ[k] RingAt k 3 // (reduce k).comp g = reduce k} := by
  let y (c : k) := eps k 3 + algebraMap k (RingAt k 3) c * eps k 3 ^ 2
  have hy (c : k) : reduce k (y c) = eps k 2 := (lift_iff k _).mpr ⟨c, rfl⟩
  refine Equiv.ofBijective (fun c => ⟨cubicLift k (y c) (hy c), reduce_cubicLift k _ _⟩) ⟨?_, ?_⟩
  · intro a b hab
    have e := DFunLike.congr_fun (congrArg Subtype.val hab) (eps k 3)
    dsimp only at e
    rw [cubicLift_eps, cubicLift_eps] at e
    exact top_injective k 2 (add_left_cancel e)
  · rintro ⟨g, hg⟩
    have h : reduce k (g (eps k 3)) = eps k 2 :=
      (DFunLike.congr_fun hg (eps k 3)).trans (reduce_eps k)
    obtain ⟨c, hc⟩ := (lift_iff k _).mp h
    exact ⟨c, Subtype.ext (AdjoinRoot.algHom_ext ((cubicLift_eps k (y c) (hy c)).trans hc.symm))⟩

/-- The classification reads off the chosen scalar on the generator. -/
theorem cubicEquiv_eps (c : k) :
    (cubicEquiv k c).val (eps k 3) = eps k 3 + algebraMap k (RingAt k 3) c * eps k 3 ^ 2 := by
  unfold cubicEquiv
  exact cubicLift_eps k _ ((lift_iff k _).mpr ⟨c, rfl⟩)

/-- The specified class at t ↦ ε for the quadratic relation is nonzero
in every presentation when k is nonzero. -/
theorem square_obstructed [Nontrivial k] {ι : Type u} (S : Generators k (RingAt k 2) ι) :
    atPoint S (AlgHom.id k _) (reduce k) (reduce_surjective k) ≠ 0 := by
  rw [Ne, atPoint_zero_iff _ _ _ _ (reduce_square k), square_lift_iff]
  exact not_subsingleton k

/-- The specified class for the cubic relation vanishes in every presentation. -/
theorem cube_unobstructed {ι : Type u} (S : Generators k (RingAt k 3) ι) :
    letI := (reduce k).toAlgebra
    atPoint S (reduce k) (reduce k) (reduce_surjective k) = 0 := by
  letI := (reduce k).toAlgebra
  apply (atPoint_zero_iff _ _ _ _ (reduce_square k)).mpr
  exact ⟨AlgHom.id _ _, rfl⟩

/-- Both obstruction calculations at the canonical free presentations. -/
theorem specified_contrast [Nontrivial k] :
    letI := (reduce k).toAlgebra
    atPoint (Generators.self k (RingAt k 2)) (AlgHom.id k _) (reduce k) (reduce_surjective k) ≠ 0 ∧
    atPoint (Generators.self k (RingAt k 3)) (reduce k) (reduce k) (reduce_surjective k) = 0 :=
  ⟨square_obstructed _ _, cube_unobstructed _ _⟩

end SHIGURE.Jet
