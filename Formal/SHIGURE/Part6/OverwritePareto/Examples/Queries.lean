import Formal.SHIGURE.Part6.OverwritePareto.Network.Examples
import Formal.SHIGURE.Part6.RepairObservation.Network.Probes

/-! # Reading the original translations in Examples 21.29 and 21.33

## Implementation notes

The menu has one index. Its reply is obtained by a primitive edge probe
of Construction 21.1 at the zero state, before any replacement is made.
The whole scalar input is admissible in each diagram by `full_input`.
Evaluating the edge explicitly identifies the reply with that input.
-/

namespace SHIGURE.Ariadne.Overwrite
open Network
open scoped SHIGURE.Ariadne.Overwrite
variable {R : Type*} [CommRing R]

/-- A singleton menu measuring the named original operation at zero
with the known constant part removed. -/
def reading {W : Cells Unit} (D : Primitives R R R W) (e : Edge Unit) :
    Unit → R → R := fun _ v => D.read v (.edge e 0 LinearMap.id)

/-- The singleton menu reads the actual operation and subtracts only
the shift specified at the origin of the parameter space. -/
theorem reading_eq {W : Cells Unit} (D : Primitives R R R W) (e : Edge Unit) (v : R) :
    reading D e () v = D.edge v e 0 - D.t₀ e := by
  rw [reading, Primitives.read, map_zero, zero_add]
  rfl

/-- Example 21.29, serial path. The upstream shift is observable. -/
theorem Chain.reading_f (v : R) : reading (Chain.data R) f () v = v := by
  rw [reading_eq, Chain.upstream, zero_add]
  exact sub_zero _

/-- Example 21.29, parallel edges. Reading either original edge
recovers the common shift. -/
theorem Parallel.reading_eq_input (e : Edge Unit) (v : R) :
    reading (Parallel.data R) e () v = v := by
  rw [reading_eq, Parallel.edge, zero_add]
  exact sub_zero _

/-- Example 21.33. The second, forbidden edge carries the parameter. -/
theorem Independent.reading_g (v : R) :
    reading (Independent.data R) g () v = v := by
  rw [reading_eq, Primitives.edge, Independent.initial_g, map_zero, zero_add]
  exact sub_zero _

end SHIGURE.Ariadne.Overwrite
