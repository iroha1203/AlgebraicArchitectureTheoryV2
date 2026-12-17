import Formal.SHIGURE.Part4.Ariadne.EliminateRows
import Formal.SHIGURE.Part4.Ariadne.BlocksSection

/-! # A section and two projections computed by the finite elimination in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Eliminate
universe o u v
variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y) [DecidableEq k]
  (cols : List X) (rows : List (Y →ₗ[k] k))
  (span : Submodule.span k {x | x ∈ cols} = ⊤)
  (sep : ∀ y y' : Y, (∀ a ∈ rows, a y = a y') → y = y')

include span sep

/-- Theorem 11.7, step 5. Basis columns span and coordinate rows separate
points, hence the algorithm gives a generalized inverse on all inputs. -/
theorem generalized (x : X) : D (solve D cols rows (D x)) = D x :=
  sep _ _ fun a ha => solve_rows D 0 cols a span rows ha x

/-- Step 5. Restrict the computed transformation to the image to obtain
the section used by (11.9), with no search for preimages. -/
def sectionMap : Blocks.Section D where
  lift := (solve D cols rows).comp (LinearMap.range D).subtype
  right y := by
    obtain ⟨x, hx⟩ := y.property
    change D (solve D cols rows y.val) = y.val
    rw [← hx, generalized D cols rows span sep]

/-- Step 5. Computing the projected right hand side decides image
membership once the coordinate rows separate points. -/
theorem image_iff (y : Y) :
    y ∈ LinearMap.range D ↔ D (solve D cols rows y) = y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact generalized D cols rows span sep x
  · exact fun h => ⟨_, h⟩

/-- Step 5. The residual operator generates the entire internal kernel
and acts identically there, also for singular systems. -/
theorem kernel :
    LinearMap.range (residual D (solve D cols rows)) = LinearMap.ker D := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change D (z - solve D cols rows (D z)) = 0
    rw [map_sub, generalized D cols rows span sep, sub_self]
  · intro hx
    refine ⟨x, ?_⟩
    change x - solve D cols rows (D x) = x
    rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]

/-- Step 5. Applying the computed image projection twice makes no
further change, by the generalized inverse law for the supplied bases. -/
theorem image_idempotent (y : Y) :
    D (solve D cols rows (D (solve D cols rows y))) = D (solve D cols rows y) :=
  generalized D cols rows span sep _

/-- Step 5. The kernel projection fixes its output. This remains true
when D is zero or when there are no source columns. -/
theorem residual_idempotent (x : X) :
    residual D (solve D cols rows) (residual D (solve D cols rows) x) =
      residual D (solve D cols rows) x := by
  let y := residual D (solve D cols rows) x
  have h : y ∈ LinearMap.ker D := by
    rw [← kernel D cols rows span sep]
    exact ⟨x, rfl⟩
  change y - solve D cols rows (D y) = y
  rw [LinearMap.mem_ker.mp h, map_zero, sub_zero]

end SHIGURE.Ariadne.Eliminate
