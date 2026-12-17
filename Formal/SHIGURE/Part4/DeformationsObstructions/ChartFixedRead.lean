import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFixedNames

/-! # Representing the raw fixed coefficients by independent variables -/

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
variable [∀ x, Module.Free k (P.A x)]
  [∀ x, Module.Finite k (P.A x)]
  (T : Type u) [CommRing T] [Algebra k T]

/-- Assigning and reading all the fixed coordinates are inverse operations. -/
def coordinates : P.Constants K L T ≃ (Name P K L → T) where
  toFun := entries P K L T
  invFun := assign P K L T
  left_inv c := by
    apply ext
    · intro i
      exact (Chart.read k (P.A i.val.2.1) T).symm_apply_apply (c.edge i)
    · intro i
      exact (Chart.read k (P.A (K.tgt i)) T).symm_apply_apply (c.face i)
  right_inv f := by
    funext i
    rcases i with ⟨e,j⟩ | ⟨a,j⟩
    · exact congrFun ((Chart.read k (P.A e.val.2.1) T).apply_symm_apply
        (fun l => f (.inl ⟨e,l⟩))) j
    · exact congrFun ((Chart.read k (P.A (K.tgt a)) T).apply_symm_apply
        (fun l => f (.inr ⟨a,l⟩))) j

variable {P K L T} {B : Type u} [CommRing B] [Algebra k B]

/-- A fixed variable specializes to exactly its prescribed value. -/
theorem coordinate_map (f : B →ₐ[k] T) (c : P.Constants K L B) (i : Name P K L) :
    coordinates P K L T (c.map f) i = f (coordinates P K L B c i) := by
  rcases i with ⟨e,j⟩ | ⟨a,j⟩
  · exact Chart.read_map k (P.A e.val.2.1) f.toLinearMap (c.edge e) j
  · exact Chart.read_map k (P.A (K.tgt a)) f.toLinearMap (c.face a) j

variable [Finite (Edge V)] [Finite K.F]

/-- Evaluating the generic data is substitution in the corresponding variables. -/
theorem coordinate_generic (f : FreeRing P K L →ₐ[k] T) (i : Name P K L) :
    coordinates P K L T ((generic P K L).map f) i = f (Chart.variableAt k (Name P K L) i) := by
  rw [coordinate_map]
  exact congrArg f (congrFun ((coordinates P K L _).apply_symm_apply
    (Chart.variableAt k (Name P K L))) i)

end Constants
end Core

end SHIGURE.AffineReduction
