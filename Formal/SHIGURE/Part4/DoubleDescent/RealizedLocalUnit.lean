import Formal.SHIGURE.Part2.Schemes.AffineFppfRefinement

/-! # Unit conditions on the actual charts of Definition 10.7

## Implementation notes

An individual member of an fppf cover need not be faithfully flat over
the whole base. For sections on a scheme, test the inverse images of
the basic open instead. Joint surjectivity suffices and includes the
empty scheme.
-/

noncomputable section
namespace SHIGURE.RealizedLocal
open AlgebraicGeometry CategoryTheory SchemeDescent
universe u v
variable {S : Scheme.{u}}

/-- Detect a global unit on an arbitrary jointly surjective family. -/
theorem unit_iff {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (cover : ∀ x : S, ∃ i, ∃ y : X i, f i y = x) (g : Γ(S, ⊤)) :
    IsUnit g ↔ ∀ i, IsUnit ((f i).appTop g) := by
  refine ⟨fun h i => h.map (f i).appTop.hom, fun h => ?_⟩
  apply S.toRingedSpace.isUnit_of_isUnit_germ ⊤ g
  intro x _
  apply (S.mem_basicOpen_top g x).mp
  obtain ⟨i, y, rfl⟩ := cover x
  change y ∈ (f i) ⁻¹ᵁ S.basicOpen g
  rw [Scheme.preimage_basicOpen_top, (X i).basicOpen_of_isUnit (h i)]
  trivial

/-- The unit clause on polynomial and tensor coefficient charts. -/
theorem unit_fppf (C : FppfCover.{u,v} S) (g : Γ(S, ⊤)) :
    IsUnit g ↔ ∀ i, IsUnit ((C.f i).appTop g) :=
  unit_iff C.f (fun x => ⟨C.idx x, C.covers x⟩) g

/-- The unit clause on the charts for sheaves and finite copies. -/
theorem unit_open (C : Scheme.OpenCover.{u} S) (g : Γ(S, ⊤)) :
    IsUnit g ↔ ∀ i, IsUnit ((C.f i).appTop g) :=
  unit_iff C.f (fun x => ⟨C.idx x, C.covers x⟩) g

end SHIGURE.RealizedLocal
