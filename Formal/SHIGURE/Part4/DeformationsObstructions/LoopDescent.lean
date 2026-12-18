import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGlobal

/-! # Descent of arrows in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} [Groupoid.{w} D.G]
namespace View
variable (V : View D) {x y : D.G}

/-- Comparisons of two global objects over each member of the cover. -/
abbrev Pieces (D : Diagram.{u,v,t,r,z} U) (x y : D.G) :=
  ∀ i, D.obj (everywhere (piece U i) x) ⟶ D.obj (everywhere (piece U i) y)

/-- Usual matching condition, on arbitrary common subdomains. -/
def Match (b : Pieces D x y) : Prop :=
  ∀ (A : Region U) (i j : I) (hi : A ≤ piece U i) (hj : A ≤ piece U j),
    D.cut hi (b i) = D.cut hj (b j)

/-- Descent for all arrows between global objects of the family.
There is no reference to the fixed local objects in this condition. -/
def Descent : Prop :=
  ∀ (x y : D.G) (b : Pieces D x y), Match b →
    ∃! f : x ⟶ y, ∀ i, V.read (piece U i) f = b i

/-- Restriction of a global arrow always satisfies matching. -/
theorem matching (f : x ⟶ y) : Match (D := D) (x := x) (y := y)
    (fun i => V.read (piece U i) f) := by
  intro A i j hi hj
  rw [V.cut,V.cut]

/-- Uniqueness in descent separates arrows on the members. -/
theorem separated (h : V.Descent) (f b : x ⟶ y)
    (e : ∀ i, V.read (piece U i) f = V.read (piece U i) b) : f = b :=
  (h x y _ (V.matching b)).unique e (fun _ => rfl)

end View

end SHIGURE.Banded.Loop
