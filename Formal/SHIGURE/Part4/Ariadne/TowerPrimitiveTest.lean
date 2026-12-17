import Formal.SHIGURE.Part4.Ariadne.TowerPrimitiveIdentity
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # A comparison depends on the prescribed face arrow in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory ReferenceExample
universe u
variable {G : Type u} [CommGroup G]

/-- For the same two loops, identity functors preserve the primitive
data exactly when the two comparison elements agree. -/
theorem comparison_iff (g h : G) :
    Preserves (identity (ReferenceExample.p G) (𝟭 _) _) (frame g) (frame h) ↔ g = h := by
  constructor
  · intro a
    have e := a.compare ()
    rw [send_identity, compare_arrow, compare_arrow] at e
    exact e
  · rintro rfl
    exact preserves_identity _

/-- Both outcomes occur with the very same projection and chosen lifts. -/
theorem test [Nontrivial G] (g : G) :
    Preserves (identity (ReferenceExample.p G) (𝟭 _) _) (frame g) (frame g) ∧
    ∃ h : G, ¬ Preserves (identity (ReferenceExample.p G) (𝟭 _) _) (frame g) (frame h) := by
  obtain ⟨h, he⟩ := exists_ne g
  exact ⟨preserves_identity _, h, fun a => he ((comparison_iff g h).mp a).symm⟩

end SHIGURE.Ariadne.TowerMap
