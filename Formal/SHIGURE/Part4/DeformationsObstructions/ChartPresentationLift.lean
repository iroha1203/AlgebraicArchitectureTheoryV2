import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPresent
import Formal.SHIGURE.Part4.HomologicalFoundations.SquarePoint

/-! # The reference family as a morphism of extensions -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K)
namespace Constants
variable {P K L} {S : Type u} [CommRing S] [Algebra k S]
  (c : P.Constants K L S)
  (T : Type u) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]

variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)
namespace Comparison
variable {c} {a : (P.extend T).C2 K}
  (src : P.Source (f.restrictScalars k) K a)
  (idn : c.over T = src.constants L)
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
  [Finite (Edge V)] (v : c.Valid)
open Algebra SquareZero
variable [Algebra c.Ring D] [IsScalarTower S c.Ring D]


/-- The algebra structure of the presentation evaluates to the
original quotient projection on every ambient polynomial. -/
theorem projection_eq (c : P.Constants K L S) (z : Ambient P K L S) :
    algebraMap (quotientGenerators c.relations).toExtension.Ring c.Ring z = c.project z := by
  let G := quotientGenerators c.relations
  have a : MvPolynomial.aeval (R := S) G.val = c.project := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  exact (G.algebraMap_apply z).trans (DFunLike.congr_fun a z)

/-- Construct the morphism of extensions from the reference edge lifts of
Section 12.4. The equation p fixes the algebra structure at the specified
point of Theorem 12.2. This construction only uses surjectivity of f,
before the square-zero condition enters the conormal evaluation. -/
def presentationLift (hp : Function.Surjective f)
    (p : IsScalarTower.toAlgHom S c.Ring D = point f src idn v) :
    (quotientGenerators c.relations).toExtension.Hom (Extension.ofSurjective f hp) := by
  let g := c.atFamily T (reference f src idn)
  refine ⟨g.toRingHom,g.commutes,fun z => ?_⟩
  have eqn : f.comp g = (IsScalarTower.toAlgHom S c.Ring D).comp c.project := by
    rw [p]
    exact reference_over f src idn v
  exact (DFunLike.congr_fun eqn z).trans
    (congrArg (algebraMap c.Ring D) (projection_eq c z).symm)

/-- Every such morphism yields an actual lift of the point on the
polynomial ambient space. -/
theorem lift_over (hp : Function.Surjective f)
    (p : IsScalarTower.toAlgHom S c.Ring D = point f src idn v)
    (F : (quotientGenerators c.relations).toExtension.Hom (Extension.ofSurjective f hp)) :
    f.comp F.toAlgHom = (point f src idn v).comp c.project := by
  rw [← p]
  apply AlgHom.ext
  intro z
  exact (F.algebraMap_toRingHom z).trans
    (congrArg (algebraMap c.Ring D) (projection_eq c z))

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
