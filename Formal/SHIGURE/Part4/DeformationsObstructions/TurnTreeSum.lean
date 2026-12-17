import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeCut
import Mathlib.Data.Fintype.EquivFin

/-! # Rooted potentials from the edge cuts of a finite tree -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph
variable (G : Graph V E) (A : Set (V ⊕ E)) {M : Type w} [AddCommGroup M] (c : E → M)
open scoped Classical
variable [Finite E]

/-- Sum of contributions relative to an arbitrary root. -/
def potential (r x : V) : M :=
  letI := Fintype.ofFinite E
  ∑ e : E, (G.contribution A c e x - G.contribution A c e r)

/-- The root has zero displacement. -/
theorem potential_root (r : V) : G.potential A c r r = 0 := by
  simp [potential]

/-- On a given edge all other terms cancel. -/
theorem potential_sub (t : G.Tree A) (r : V) {e : E} (he : Sum.inr e ∈ A) :
    G.potential A c r (G.dst e) - G.potential A c r (G.src e) = c e := by
  letI := Fintype.ofFinite E
  unfold potential
  rw [← Finset.sum_sub_distrib]
  simp only [sub_sub_sub_cancel_right]
  rw [Finset.sum_eq_single e]
  · exact G.across_self A c t he
  · intro d _ hd
    exact sub_eq_zero.mpr (G.across_other A c he hd)
  · exact fun h => (h (Finset.mem_univ _)).elim

end Graph

end SHIGURE.Rotation
