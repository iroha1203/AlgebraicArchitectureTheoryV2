import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelativeMaps
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEdges
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGauge

/-! # Constraints on actual lifts and comparisons before extracting coefficients (Section 12.4) -/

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

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable (L : Layout K) (E : Set L.Candidate)

/-- Prescribed comparisons must hold on the original fixed face paths. -/
def Respects : Prop :=
  ∀ i ∈ L.P.faces, ∀ x, c i + P.word B S.family (K.left i) x =
    P.word B S.family (K.right i) x

/-- Keep the prescribed reference operations on all locked edges. -/
def Keeps (g : S.Edges) : Prop :=
  ∀ i ∈ locked K L E, S.forget g i = S.family i

/-- All actual lifts satisfying the law and both edge restrictions. -/
abbrev Actual :=
  {g : S.Edges // S.Keeps L E g ∧ P.Law K B c (S.forget g)}

/-- All actual comparisons. On a fixed vertex the map itself must be the identity. -/
abbrev Arrow (g h : S.Actual L E) :=
  {b : P.Gauge π // (∀ i ∈ L.P.vertices, ∀ x, (b i).val x = x) ∧
    P.Intertwines π (S.forget g.val) (S.forget h.val) b}

variable [∀ x, Module.Free k (P.A x)]

/-- Changing a reference edge leaves the operation unchanged precisely for
the zero translation at its target. -/
theorem same_edge (h : (P.tensor (Kernel π)).Values) (i : Edge V) :
    S.changeBy h i = S.family i ↔ h i = 0 := by
  constructor
  · intro a
    have e := S.change_apply h i 0
    rw [a] at e
    apply faithful π (P.A i.2.1)
    rw [map_zero]
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  · intro a
    apply (translation (P.ρ i) B).injective
    exact (S.change_apply h i 0).trans (by rw [a,map_zero,zero_add]; rfl)

/-- Locked operations match if and only if their coefficients vanish. -/
theorem keeps_iff (h : (P.tensor (Kernel π)).Values) :
    S.Keeps L E (S.lifts h) ↔ h ∈ (P.tensor (Kernel π)).allowed K L E :=
  ⟨fun a i hi => (S.same_edge h i).mp (a i hi),fun a i hi => (S.same_edge h i).mpr (a i hi)⟩

end Source
end Core

end SHIGURE.AffineReduction
