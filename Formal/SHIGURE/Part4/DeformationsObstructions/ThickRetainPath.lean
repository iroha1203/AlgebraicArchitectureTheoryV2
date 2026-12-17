import Formal.SHIGURE.Part4.DeformationsObstructions.ThickRelative

/-! # Restriction to a fixed path commutes with propagation (Section 12.4) -/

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
variable (L : Layout K) (S : Set L.Candidate)

/-- A correction vanishing on every fixed edge contributes zero
along every path of the fixed part, including empty paths. -/
theorem sum_zero (h : P.Values) (e : ∀ i ∈ L.P.edges, h i = 0) (p : Path x y)
    (a : Along L.P.edges p) : P.accumulate h p = 0 := by
  induction p with
  | nil => rfl
  | @cons y z p b ih =>
    change P.ρ ⟨y,z,b⟩ (P.accumulate h p) + h ⟨y,z,b⟩ = 0
    rw [ih a.1,map_zero,e _ a.2,zero_add]

/-- Preservation of the fixed face condition by the first differential. -/
theorem d1_mem (h : P.Values) (a : h ∈ P.allowed K L S) :
    P.d1 K h ∈ P.faces K L := by
  intro i hi
  have e := ((P.permitted K L S h).mp a).1
  change P.accumulate h (K.left i) - P.accumulate h (K.right i) = 0
  rw [P.sum_zero K L h e _ (L.P.face i hi).2.2.1,
    P.sum_zero K L h e _ (L.P.face i hi).2.2.2,sub_zero]

/-- With no candidate excluded, vanishing on the fixed edges suffices. -/
theorem allowed_all (h : P.Values) : h ∈ P.allowed K L Set.univ ↔
    ∀ e ∈ L.P.edges, h e = 0 := by
  rw [permitted]
  exact ⟨And.left,fun e => ⟨e,fun _ a => (a trivial).elim⟩⟩

/-- At full scope, all relative vertex changes preserve the fixed edges. -/
theorem vertices_all (b : P.C0) : b ∈ P.vertices K L Set.univ ↔
    ∀ x ∈ L.P.vertices, b x = 0 := by
  rw [vertex_iff,allowed_all]
  refine ⟨And.left,fun e => ⟨e,fun i hi => ?_⟩⟩
  change b i.2.1 - P.ρ i (b i.1) = 0
  rw [e _ (L.P.edge i hi).1,e _ (L.P.edge i hi).2,map_zero,sub_zero]

end Core

end SHIGURE.AffineReduction
