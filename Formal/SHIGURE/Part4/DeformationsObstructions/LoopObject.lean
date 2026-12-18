import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGluing

/-! # Objects and comparisons of the correction groupoid of Proposition 12.18

## Implementation notes

Use all common domains when spelling out the comparison square.
The largest double overlap gives the usual condition, and restriction
to smaller regions makes compatibility available on a triple without
having to choose presentations of intersections a second time.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {g : Transitions D}
  {A B : Region U} {i j k l : I}

/-- A correction giving an actual coherent family, on the fixed local
objects and relative to the reference transitions g. -/
def Fixed (g : Transitions D) := {a : Family D // Ordered g a}

namespace Fixed

/-- The corrected transitions underlying an object. -/
def edges (x : Fixed g) : Transitions D := correct g x.val

/-- They are compatible on the full triple overlaps. -/
theorem coherent (x : Fixed g) : x.edges.Coherent :=
  (ordered_iff g _).mp x.property

/-- Automorphisms independently chosen on the individual members. -/
abbrev Vertices (D : Diagram.{u,v,t,r,z} U) :=
  ∀ i : I, D.obj (here i (le_refl (piece U i))) ⟶ D.obj (here i (le_refl (piece U i)))

/-- Read a local comparison on any common domain. -/
def atVertex (b : Vertices D) (hi : A ≤ piece U i) :
    D.obj (here i hi) ⟶ D.obj (here i hi) :=
  D.cut hi (b i)

omit [LinearOrder I] in
/-- Evaluate a vertex comparison by restriction to the common domain. -/
theorem atVertex_apply (b : Vertices D) (hi : A ≤ piece U i) :
    atVertex b hi = D.cut hi (b i) := rfl

/-- The explicit squares on all double overlaps. -/
structure Arrow (x y : Fixed g) where
  /-- An automorphism on each member. -/
  app : Vertices D
  /-- The restricted automorphisms intertwine the two corrected systems. -/
  square : ∀ {A : Region U} {i j : I} (hi : A ≤ piece U i) (hj : A ≤ piece U j),
    x.edges.entry hi hj ≫ atVertex app hi = atVertex app hj ≫ y.edges.entry hi hj

/-- There are no additional identifications of comparisons. -/
theorem ext {x y : Fixed g} {a b : Arrow x y} (e : ∀ i, a.app i = b.app i) : a = b := by
  cases a
  cases b
  exact Arrow.mk.injEq .. |>.mpr (funext e)

end Fixed

end SHIGURE.Banded.Loop
