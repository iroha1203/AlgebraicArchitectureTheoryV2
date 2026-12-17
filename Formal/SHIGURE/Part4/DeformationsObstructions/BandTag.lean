import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverCoefficients
import Mathlib.CategoryTheory.Groupoid

/-! # Names for local and global objects restricted to an intersection -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

variable {G : Type t}

/-- A local object is available on its member and a global object on the union. -/
def domain (U : I → Set X) : I ⊕ G → Set X
  | .inl i => U i
  | .inr _ => whole U

/-- Names available at this intersection. The names do not identify isomorphic objects. -/
abbrev Tag (G : Type t) (A : Region U) := {k : I ⊕ G // A.val ⊆ domain U k}

/-- Keep the name when moving to a smaller region. -/
def narrow {A B : Region U} (h : A ≤ B) (i : Tag G B) : Tag G A :=
  ⟨i.val,Set.Subset.trans h i.property⟩

/-- The chosen local object on a member, read on a subregion. -/
def here {A : Region U} (i : I) (h : A ≤ piece U i) : Tag G A := ⟨.inl i,h⟩

/-- A global object restricted to this region. -/
def everywhere (A : Region U) (x : G) : Tag G A := ⟨.inr x,subset_whole U A⟩

end SHIGURE.Banded
