import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRepresent
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordReduce

/-! # Reduction of actual affine families on the relative chart

## Implementation notes

Define scalar change directly at the operations. Defining it by the
point equivalence would put the naturality required by Theorem 12.2
into the definition. The given face alignment lets us test the law
at zero without requiring surjectivity of the algebra map.
-/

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

/-- Change scalars on an actual edge by changing its translation
and keeping the prescribed linear part. -/
def specialize (g : P.Family T) : P.Family D :=
  fun e => realize (P.ρ e) D
    (reduce (f.restrictScalars k) (P.A e.2.1) (P.values T g e))

/-- Every input commutes with reduction. -/
theorem specializes (g : P.Family T) (e : Edge V) :
    Reduces (f.restrictScalars k) (P.ρ e) (g e) (specialize f g e) := by
  rw [reduces_iff,specialize,realize_zero]
  rfl

/-- The fixed edge constraints are preserved. -/
def mapExtensions (g : c.Extensions T) : c.Extensions D := by
  refine ⟨specialize f g.val,fun i => ?_⟩
  rw [values,specialize,realize_zero,g.property]
  exact c.over_edge f i

/-- Apply scalar change to the actual operations and prove the law
at the test point using the agreement of the linear parts. -/
def mapModels (v : c.Valid) [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
    (g : c.Models T) : c.Models D := by
  refine ⟨c.mapExtensions f g.val,?_⟩
  rw [P.law_iff K D (c.valid_map (IsScalarTower.toAlgHom k S D) v).aligned]
  funext i
  have h (p : Path (K.src i) (K.tgt i)) :=
    P.reduce_word (f.restrictScalars k) g.val.val _ (specializes f g.val.val) p 0
  have e := congrArg (reduce (f.restrictScalars k) (P.A (K.tgt i))) (g.property i 0)
  have hc : reduce (f.restrictScalars k) (P.A (K.tgt i)) ((c.over T).face i) =
      (c.over D).face i := congrFun (c.over_face f) i
  rw [map_add,h,h,hc,map_zero] at e
  exact sub_eq_zero.mpr e

end Constants
end Core

end SHIGURE.AffineReduction
