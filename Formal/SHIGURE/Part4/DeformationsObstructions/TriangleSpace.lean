import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! # The six points in Example 12.14

## Implementation notes

An edge is indexed by its opposite vertex. This gives exactly three
edges without a quotient by reversal. Incidence is inequality of indices,
and a repeated cover member still has both incident edges.
 -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace

/-- Vertices on the left and opposite edges on the right. -/
abbrev Point := Fin 3 ⊕ Fin 3

/-- Label a vertex. -/
abbrev vertex (i : Fin 3) : Point := Sum.inl i

/-- Label the edge opposite vertex i. -/
abbrev edge (i : Fin 3) : Point := Sum.inr i

/-- There are six points. -/
theorem size : Fintype.card Point = 6 := by decide

/-- An open containing a vertex contains both incident edges. -/
def topology : TopologicalSpace Point where
  IsOpen U := ∀ i j, i ≠ j → vertex i ∈ U → edge j ∈ U
  isOpen_univ _ _ _ _ := Set.mem_univ _
  isOpen_inter _ _ h g i j e m := ⟨h i j e m.1,g i j e m.2⟩
  isOpen_sUnion _ h i j e m := by
    obtain ⟨U,a,b⟩ := m
    exact ⟨U,a,h U a i j e b⟩

attribute [scoped instance] topology

/-- The smallest open containing a given vertex. -/
def patch (i : Fin 3) : Opens Point :=
  ⟨{p | Sum.elim (fun j => j = i) (fun j => i ≠ j) p},by
    intro a b h e
    change a = i at e
    subst a
    exact h⟩

/-- Edge singletons are open. -/
theorem edge_open (i : Fin 3) : IsOpen ({edge i} : Set Point) :=
  fun _ _ _ h => (Sum.inl_ne_inr h).elim

/-- Every neighborhood of a vertex contains its patch. -/
theorem minimal {U : Set Point} (h : IsOpen U) {i : Fin 3} (m : vertex i ∈ U) :
    (patch i : Set Point) ⊆ U := by
  rintro (j|j) e
  · change j = i at e
    exact e.symm ▸ m
  · exact h i j e m

end SHIGURE.Triangle
