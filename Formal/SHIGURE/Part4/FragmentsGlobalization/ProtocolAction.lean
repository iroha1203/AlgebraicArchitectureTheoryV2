import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolLocal

/-! # The torsor identity for scheme points in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Alternating CountableTower
variable (S : Type) [CommRing S]

/-- Translate an actual scheme point by a homogeneous solution. -/
def act (g : Alternating.Group S) (p : Y S) : Y S :=
  chart S (read S p) g

/-- Translation reads back as addition on the solution sequence. -/
theorem read_act (g : Alternating.Group S) (p : Y S) :
    read S (act S g p) = shift g (read S p) := (read S).apply_symm_apply _

/-- The action is additive even on a fiber with no chosen origin. -/
theorem act_add (g h : Alternating.Group S) (p : Y S) :
    act S (g+h) p = act S g (act S h p) := by
  apply (read S).injective
  rw [read_act,read_act,read_act]
  exact Subtype.ext (add_assoc g.val h.val _)

/-- The zero translation fixes every point. -/
theorem act_zero (p : Y S) : act S 0 p = p := by
  apply (read S).injective
  rw [read_act]
  exact Subtype.ext (zero_add _)

/-- The action is simply transitive whenever a pair of points is given. -/
theorem unique_translation (p q : Y S) :
    ∃! g, act S g p = q :=
  (chart S (read S p)).bijective.existsUnique q

/-- All base changes preserve the action on actual points. -/
theorem act_natural {T : Type} [CommRing T] (f : S →ₐ[ℤ] T)
    (g : Alternating.Group S) (p : Y S) :
    specOverMap f ≫ act S g p =
      act T (linear f.toRingHom g) (specOverMap f ≫ p) := by
  rw [act,act,chart_natural,read_cut]

end SHIGURE.Protocol
