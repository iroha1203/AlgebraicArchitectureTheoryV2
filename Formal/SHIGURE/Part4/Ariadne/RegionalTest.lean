import Formal.SHIGURE.Part4.Ariadne.RegionalScope
import Formal.SHIGURE.Part4.Ariadne.RegionalExample
import Formal.SHIGURE.Part4.Ariadne.RegionalMaps

/-! # A permitted intermediate solution with no global extension -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Regional
universe u
variable {G : Type u} [CommGroup G]

/-- The omitted face obstructs global recovery, but does not obstruct
a permitted repair on the first loop, even at empty permissions. -/
theorem proper_region (g : G) (hg : g ≠ 1) :
    Nonempty (Regional.Scoped (frame g) layout firstLoop ∅) ∧
      IsEmpty (Repair (frame g) layout ∅) :=
  ⟨⟨⟨_, (regional_test g hg).2.2⟩⟩, no_repair g hg⟩

end SHIGURE.Ariadne.ReferenceExample
