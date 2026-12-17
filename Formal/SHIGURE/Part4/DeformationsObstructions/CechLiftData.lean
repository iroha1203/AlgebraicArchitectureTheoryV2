import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverCoefficients
import Mathlib.Algebra.AddTorsor.Defs

/-! # The actual lift presheaf over the intersection diagram in Theorem 12.5

## Implementation notes

Actions are required on the members and their intersections, never
on a possibly empty global space. On an empty region the singleton
lift set and the zero section group carry their unique torsor action.
 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

/-- The presheaf and local actions before any choices of lifts. -/
structure Lifts (M : Coeff.{u,v,w} U) where
  /-- The actual lifts, with functorial restriction. -/
  P : (Region U)ᵒᵖ ⥤ Type t
  /-- Local simple transitivity, including the trivial empty-region case. -/
  torsor : ∀ A : Region U, AddTorsor (sections M A) (P.obj (op A))
  /-- On an empty intersection there are no nonzero coefficients. -/
  empty : ∀ A : Region U, A.val = ∅ → Subsingleton (sections M A)
  /-- The action commutes with every restriction. -/
  compatible : letI := torsor
    ∀ {A B : Region U} (h : A ≤ B) (a : sections M B) (p : P.obj (op B)),
      P.map (homOfLE h).op (a +ᵥ p) = res M h a +ᵥ P.map (homOfLE h).op p

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)

/-- The lift set on a given intersection. -/
abbrev fiber (A : Region U) := L.P.obj (op A)

/-- The restriction between two lift sets. -/
def restrict {A B : Region U} (h : A ≤ B) : L.fiber B → L.fiber A :=
  L.P.map (homOfLE h).op

/-- A choice of lift on each member, indexed by the ordered zero-simplices. -/
abbrev Choices := ∀ s : Simplex I 0, L.fiber (overlap U s)

end Lifts

end SHIGURE.Cech
