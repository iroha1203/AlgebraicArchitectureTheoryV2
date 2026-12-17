import Formal.SHIGURE.Part4.DeformationsObstructions.ChartOriginal

/-! # Recovering actual affine lifts from strict models -/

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
  (v : c.Valid)

/-- The family over the larger ring lifts the original operations
edge by edge on every input. -/
def toActual (g : FamilyLift.Solutions (c.mapModels f v) (original f src idn)) :
    src.Actual L Set.univ := by
  have h := (c.mapModels_iff f v _ _).mp g.property
  refine ⟨fun e => ⟨g.val.val.val e,h e⟩,?_,?_⟩
  · rintro e (he | ⟨i,hi,rfl⟩)
    · apply (translation (P.ρ e) T).injective
      have eqn := g.val.val.property ⟨e,he⟩
      rw [congrArg (fun d => d.edge ⟨e,he⟩) idn] at eqn
      exact eqn
    · exact (hi trivial).elim
  · exact (congrArg (fun d => P.Law K T d g.val.val.val)
      (congrArg Constants.face idn)).mp g.val.property

/-- Conversely the reduction and frame constraints give the exact
strict fiber before any vertex identification. -/
def fromActual (g : src.Actual L Set.univ) :
    FamilyLift.Solutions (c.mapModels f v) (original f src idn) := by
  have t : ∀ i : L.P.edges,
      P.values T (src.forget g.val) i.val = (c.over T).edge i := by
    intro i
    rw [congrArg (fun d => d.edge i) idn,values,g.property.1 i.val (.inl i.property)]
    rfl
  have law : P.Law K T (c.over T).face (src.forget g.val) := by
    rw [congrArg Constants.face idn]
    exact g.property.2
  exact ⟨⟨⟨src.forget g.val,t⟩,law⟩,
    (c.mapModels_iff f v _ _).mpr (fun e => (g.val e).property)⟩

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
