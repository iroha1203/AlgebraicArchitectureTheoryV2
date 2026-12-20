import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Roots
import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Units

/-! # The global section obstruction of Example 20.11

## Implementation notes

Read a hypothetical section in the coordinate ring of the target
torus. Its Laurent coordinate is a unit. Apply the unit classification
and the parity of its exponent, independently of the function-field
argument for smaller opens.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k]

/-- Global regular choices on the actual torus are precisely the Laurent roots. -/
def globalRoots :
    Section (square k) ≃ {a : LaurentPolynomial k // a ^ 2 = parameter k} :=
  roots k (RingHom.id _) (𝟙 (torus k)) (by rw [ofHom_id, Spec.map_id])

/-- The coordinate read from any proposed global section is necessarily invertible. -/
theorem isUnit_globalRoots (s : Section (square k)) : IsUnit (globalRoots k s).val :=
  roots_unit k (RingHom.id _) (𝟙 (torus k)) (by rw [ofHom_id, Spec.map_id]) s

/-- The Laurent unit obstruction rules out every global regular section. -/
theorem no_global : IsEmpty (Section (square k)) :=
  ⟨fun s => unit_square_ne (isUnit_globalRoots k s) (globalRoots k s).property⟩

end SHIGURE.Query.Geometric
