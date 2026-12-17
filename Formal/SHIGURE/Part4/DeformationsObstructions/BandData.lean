import Formal.SHIGURE.Part4.DeformationsObstructions.BandDiagram

/-! # Identifying the automorphisms of each fixed local lift

## Implementation notes

Proposition 12.7 uses conjugation as an equality of maps of sheaves
on the overlap. We record its components on the intersection diagram,
including smaller regions, because a section on a triple intersection
need not extend to the full pair. The argument does not require
surjectivity of any restriction map. The identification is with the
whole automorphism group so every parallel arrow can be recovered.
-/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
variable {D : Diagram.{u,v,t,r,z} U} {M : Coeff.{u,v,w} U}

/-- Each identification is required on the full intersection. Only the
restriction of the automorphism sheaf to our intersection diagram is used. -/
structure Band (D : Diagram.{u,v,t,r,z} U) (M : Coeff.{u,v,w} U) where
  /-- Identification at a local object, including every automorphism. -/
  iota : ∀ {A : Region U} {i : I} (hi : A ≤ piece U i),
    sections M A ≃ (D.obj (here i hi) ⟶ D.obj (here i hi))
  /-- The additive law is composition of automorphisms. -/
  add : ∀ {A : Region U} {i : I} (hi : A ≤ piece U i) (a b : sections M A),
    iota hi (a+b) = iota hi a ≫ iota hi b
  /-- The same identification on each smaller region. -/
  natural : ∀ {A B : Region U} (h : A ≤ B) {i : I} (hi : B ≤ piece U i) (a : sections M B),
    D.cut h (iota hi a) = iota (h.trans hi) (res M h a)

namespace Band
variable (L : Band D M) {A : Region U} {i j : I} {hi : A ≤ piece U i} {hj : A ≤ piece U j}

/-- The conjugation condition on an actual transition arrow. -/
def Central (f : D.obj (here j hj) ⟶ D.obj (here i hi)) : Prop :=
  ∀ {B : Region U} (h : B ≤ A) (a : sections M B),
    L.iota (h.trans hj) a ≫ D.cut h f = D.cut h f ≫ L.iota (h.trans hi) a

/-- Fix a pair of parallel arrows and read the difference at their target. -/
def ratio (f g : D.obj (here j hj) ⟶ D.obj (here i hi)) : sections M A :=
  (L.iota hi).symm (inv g ≫ f)

end Band

end SHIGURE.Banded
