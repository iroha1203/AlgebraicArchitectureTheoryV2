import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolScheme
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceAction
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # Local trivializations of the represented solution sheaf of Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Alternating CountableTower
variable (S : Type) [CommRing S]

/-- The actual alternating fiber on an arbitrary affine test. -/
abbrev Y := specOver (k := ℤ) S ⟶ scheme alternating

/-- Identify geometric points with the solutions of Example 12.8. -/
def read : Y S ≃ Lifts S :=
  (pointsEquiv alternating S).trans
    (Equiv.subtypeEquivRight fun c => by
      rw [SemanticChanges.AffineProtocol.zero_source_solution_iff]
      exact forall_congr' fun n => by
        rw [Function.comp_apply,show algebraMap ℤ S (alternating n) = input S n
          from map_input (algebraMap ℤ S) n])

/-- Natural point comparison using the original restriction of solutions. -/
theorem read_cut {T : Type} [CommRing T] (f : S →ₐ[ℤ] T) (p : Y S) :
    read T (specOverMap f ≫ p) = restrict f.toRingHom (read S p) :=
  Subtype.ext (points_natural alternating S f p)

/-- A section identifies the group with the represented solution fiber.
The inverse is subtraction of the same section, in that order. -/
def chart (x : Lifts S) : Alternating.Group S ≃ Y S :=
  (Equiv.mk (fun g => shift g x) (fun y => gap y x)
    (fun g => gap_shift g x) (fun y => shift_gap y x)).trans (read S).symm

/-- Each chosen origin trivializes the whole functor over its domain. -/
theorem chart_natural {T : Type} [CommRing T] (f : S →ₐ[ℤ] T) (x : Lifts S)
    (g : Alternating.Group S) :
    specOverMap f ≫ chart S x g =
      chart T (restrict f.toRingHom x) (linear f.toRingHom g) := by
  apply (read T).injective
  rw [read_cut]
  simp only [chart,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact Subtype.ext (funext fun n => map_add f (g.val n) (x.val n))

end SHIGURE.Protocol
