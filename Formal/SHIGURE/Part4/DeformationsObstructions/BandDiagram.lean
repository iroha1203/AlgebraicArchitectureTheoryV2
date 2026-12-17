import Formal.SHIGURE.Part4.DeformationsObstructions.BandTag

/-! # Actual isomorphisms on intersections for Proposition 12.7

## Implementation notes

Keep only the objects used in the argument. A name refers to the
restriction of a fixed local or global object. Restriction on arrows is
between those chosen representatives, incorporating any identifications
of iterated restrictions. The functor laws are needed only on these
hom sets. Neither existence of transitions nor effective descent is
assumed here.
 -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

variable (U)

/-- The groupoids on the intersection diagram and restriction of isomorphisms
between the chosen restrictions of local and global lifts. -/
structure Diagram where
  /-- Global objects. -/
  G : Type t
  /-- Objects of the actual groupoid over each region. -/
  Obj : Region U → Type r
  /-- Isomorphisms and their composition. -/
  [cat : ∀ A, Groupoid.{z} (Obj A)]
  /-- Actual restriction of each named object. -/
  obj : ∀ {A : Region U}, Tag G A → Obj A
  /-- Restriction between the corresponding objects on a smaller region. -/
  cut : ∀ {A B : Region U} (h : A ≤ B) {i j : Tag G B},
    (obj i ⟶ obj j) → (obj (narrow h i) ⟶ obj (narrow h j))
  /-- Identities restrict to identities. -/
  cut_id : ∀ {A B : Region U} (h : A ≤ B) (i : Tag G B),
    cut h (𝟙 (obj i)) = 𝟙 _
  /-- Restrictions preserve composition. -/
  cut_comp : ∀ {A B : Region U} (h : A ≤ B) {i j k : Tag G B}
    (f : obj i ⟶ obj j) (g : obj j ⟶ obj k), cut h (f ≫ g) = cut h f ≫ cut h g
  /-- Restriction to the same region. -/
  cut_self : ∀ {A : Region U} {i j : Tag G A} (f : obj i ⟶ obj j),
    cut (le_refl A) f = f
  /-- Restriction along a chain of inclusions. -/
  cut_cut : ∀ {A B C : Region U} (h : A ≤ B) (k : B ≤ C) {i j : Tag G C}
    (f : obj i ⟶ obj j), cut h (cut k f) = cut (h.trans k) f

attribute [instance] Diagram.cat

end SHIGURE.Banded
