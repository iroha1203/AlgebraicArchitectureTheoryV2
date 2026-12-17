import Formal.SHIGURE.Part4.Ariadne.CycleLocalData

/-! # The two shared vertices in Example 11.16

## Implementation notes

Both one-edge regions use the original vertices. Reading their translations
in the order `(s, t)` distinguishes the two restriction maps. Taking only
the object of the overlap would lose both translations.
-/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower CategoryTheory

variable (T : A ≃ₗ[F] A)

/-- Example 11.16. The two regions share both endpoints and no edge. -/
abbrev overlap := (part false).inter (part true)

/-- Example 11.16. Every scope induces the same repair groupoid here
because neither candidate edge belongs to the intersection. -/
abbrev Shared := LocalRepair (diagram T) emptyPart overlap

/-- Example 11.16 API. The correction on the empty edge set vanishes. -/
theorem overlap_zero (a : Shared T) : a.solve.h = 0 := by
  apply Subtype.ext
  funext d
  exact ((Set.ext_iff.mp overlap_edges d.val).mp d.property).elim

/-- Example 11.16. The reference repair is the only shared object. -/
def sharedUnique : Unique (Shared T) where
  default := (reference T overlap).realize
  uniq a := (localRepairEquiv (diagram T) emptyPart overlap).injective
    (LocalSolution.ext ((overlap_zero T a).trans (overlap_zero T _).symm))

/-- Example 11.16 API. With no fixed vertex and no shared edge,
any two translations define an actual comparison. -/
def freeArrow (a b : Shared T) (z : A × A) : a ⟶ b where
  app x := translate F (labels z.1 z.2 x.val)
  fixed _ h := h.elim
  square d := ((Set.ext_iff.mp overlap_edges d.val).mp d.property).elim

/-- Example 11.16. Evaluation at the two vertices recovers the entire
reidentification and gives the coordinates for both restrictions. -/
def seamHom (a b : Shared T) : (a ⟶ b) ≃ A × A where
  toFun f := (vector (f.app ⟨.s, trivial, trivial⟩), vector (f.app ⟨.t, trivial, trivial⟩))
  invFun := freeArrow T a b
  left_inv f := by
    apply LocalReident.ext
    rintro ⟨x, hx⟩
    cases x <;> exact translate_vector (k := F) (A := A) _
  right_inv z := Prod.ext (vector_translate (k := F) z.1) (vector_translate (k := F) z.2)

end SHIGURE.Ariadne.RoundTrip
