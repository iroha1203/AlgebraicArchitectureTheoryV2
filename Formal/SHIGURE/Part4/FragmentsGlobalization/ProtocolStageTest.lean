import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStage
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # Tests for the actual affine protocol transitions -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory SemanticChanges.AffineProtocol
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

namespace Test
open CountableTower

/-- Every last integer gives a finite-stage arrow, even for alternating offsets. -/
theorem finite_alternating (n : ℕ) (t : ℤ) :
    ∃ f : Stage alternating n, terminal alternating n f = t :=
  (terminal alternating n).surjective t

/-- The first transition for alternating offsets cannot have zero as an image. -/
theorem misses_zero (f : Stage alternating 1) : terminal alternating 0 (drop f) ≠ 0 := by
  rw [transition,show alternating 0 = 1 from rfl]
  omega

/-- The two-periodic integer recurrence prevents any natural family. -/
theorem no_family : IsEmpty (NaturalHom (fun _ => 0) alternating) :=
  ⟨fun f => no_alternating_arrow ⟨(arrows alternating).symm (families alternating f)⟩⟩

end Test

end SHIGURE.Protocol
