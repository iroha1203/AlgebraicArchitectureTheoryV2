import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRelations

/-! # The universal property of the affine law equations -/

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
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable [Finite (Edge V)]

/-- The actual families satisfying all the laws, without identifying
isomorphic solutions. -/
abbrev Models := {g : c.Extensions T // P.Law K T (c.over T).face g.val}

/-- Fixed faces vanish automatically, and testing the ideal of moving
faces is equivalent to the law at every input of every face. -/
theorem relations_iff (v : c.Valid) (f : Ambient P K L S →ₐ[S] T) :
    c.relations ≤ RingHom.ker f ↔ P.Law K T (c.over T).face (c.ambientEquiv T f).val := by
  have a := (c.valid_map (IsScalarTower.toAlgHom k S T) v).aligned
  rw [relations,Ideal.span_le,P.law_iff K T a]
  constructor
  · intro h
    funext i
    by_cases e : i ∈ L.P.faces
    · exact c.fixed_zero T v _ i e
    apply (Chart.read_zero_iff k (P.A (K.tgt i)) _).mp
    intro j
    have t : f (c.formula ⟨⟨i,e⟩,j⟩) = 0 := h (Set.mem_range_self _)
    rw [formula_apply] at t
    exact t
  · rintro h _ ⟨i,rfl⟩
    change f (c.formula i) = 0
    rw [formula_apply,h,Pi.zero_apply,map_zero,Pi.zero_apply]

omit [Algebra k T] [IsScalarTower k S T] in
/-- Evaluation, with no assumption of injectivity or surjectivity. -/
theorem project_le (f : c.Ring →ₐ[S] T) :
    c.relations ≤ RingHom.ker (f.comp c.project) := by
  intro z hz
  change f (c.project z) = 0
  have h : c.project z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  rw [h,map_zero]

end Constants
end Core

end SHIGURE.AffineReduction
