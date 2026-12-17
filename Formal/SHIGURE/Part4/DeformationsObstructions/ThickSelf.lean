import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTranslate
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickComplex

/-! # Actual stabilizers as closed relative translations (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

open CategoryTheory
namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K) (E : Set L.Candidate)
variable [∀ x, Module.Free k (P.A x)]
variable (g : S.Actual L E)

/-- A self-comparison fixes all edges precisely when the differential is zero. -/
theorem self_iff (b : P.Gauge π) :
    P.Intertwines π (S.forget g.val) (S.forget g.val) b ↔
      (P.tensor (Kernel π)).d0 (P.gauges π b) = 0 := by
  rw [S.translate_iff]
  exact ⟨fun h => add_left_cancel (h.symm.trans (add_zero _).symm),
    fun h => by rw [h,add_zero]⟩

/-- Endpoint preservation and fixed vertices give a closed relative cochain. -/
def stabilizes (b : S.Arrow L E g g) : (P.tensor (Kernel π)).stabilizer K L E := by
  have p := (S.self_iff L E g _).mp b.property.2
  have v : P.gauges π b.val ∈ (P.tensor (Kernel π)).vertices K L E := by
    rw [vertex_iff,p]
    exact ⟨fun i hi => (P.stationary π b.val i).mp (b.property.1 i hi),
      Submodule.zero_mem _⟩
  exact ⟨⟨_,v⟩,Subtype.ext p⟩

/-- Every closed vertex label acts by an actual self-comparison. -/
def fixes (b : (P.tensor (Kernel π)).stabilizer K L E) : S.Arrow L E g g :=
  ⟨(P.gauges π).symm b.val.val,fun i hi => (P.stationary π _ i).mpr (by
    rw [Equiv.apply_symm_apply]; exact b.val.property.1 i hi),
    (S.self_iff L E g _).mpr (by
      rw [Equiv.apply_symm_apply]
      have eqn : (P.tensor (Kernel π)).r0 K L E b.val = 0 := b.property
      exact congrArg Subtype.val eqn)⟩

end Source
end Core

end SHIGURE.AffineReduction
