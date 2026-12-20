import Formal.SHIGURE.Part6.RepairObservation.Readings.Permission
import Formal.SHIGURE.Part6.RepairObservation.Readings.Frozen

/-! # Individual face responses and shared variables in Example 21.7

## Implementation notes

The actual two words on the network give the separate equations.
A solution for a single face always exists. The two numerical relations
recover different input coordinates, and combining them requires using
the very same u and z on both faces. No equation constrains h.
-/

noncomputable section

namespace SHIGURE.Ariadne.Network.Readings
open Correction Module Query.Decision
open AffineTower

/-- Both local equations, on the original operations and at every state. -/
theorem local_equations (x y u h z w : F) :
    let L := corrected true x y u h z w
    ((∀ t, word L (cells.left false) t = word L (cells.right false) t) ↔ u + z = x) ∧
    ((∀ t, word L (cells.left true) t = word L (cells.right true) t) ↔ u - z + w = y) := by
  intro L
  constructor
  · simp only [L, first_word, (inputs true x y u h z w _).1, add_assoc, add_right_inj,
      forall_const]
  · simp only [L, reflected_word, (inputs true x y u h z w _).2, sub_eq_add_neg, add_assoc,
      add_right_inj, forall_const]

/-- Each local decision is constant even with an empty observation. -/
theorem local_decisions (x y : F) :
    (∃ u z : F, u + z = x) ∧ (∃ u z w : F, u - z + w = y) :=
  ⟨⟨x, 0, add_zero _⟩, ⟨y, 0, 0, by simp⟩⟩

variable {O : Type*} (r : F × F → O)

/-- The first face requires exactly enough information to recover x. -/
theorem first_numbers :
    Query.Selects r (fun v a : F × F => a.1 + a.2 = v.1) ↔ Query.Sufficient r Prod.fst := by
  constructor
  · rintro ⟨f, hf⟩ v w h
    have hv := hf v
    exact hv.symm.trans ((congrArg (fun t => (f t).1 + (f t).2)
      (Subtype.ext h)).trans (hf w))
  · intro h
    obtain ⟨g, hg, _⟩ := (Query.factor_iff r Prod.fst).mpr h
    exact ⟨fun t => (g t, 0), fun v => (add_zero _).trans (congrFun hg v).symm⟩

/-- The other face requires exactly enough information to recover y. -/
theorem second_numbers :
    Query.Selects r (fun v (a : F × F × F) => a.1 - a.2.1 + a.2.2 = v.2) ↔
      Query.Sufficient r Prod.snd := by
  constructor
  · rintro ⟨f, hf⟩ v w h
    exact (hf v).symm.trans ((congrArg (fun t => (f t).1 - (f t).2.1 + (f t).2.2)
      (Subtype.ext h)).trans (hf w))
  · intro h
    obtain ⟨g, hg, _⟩ := (Query.factor_iff r Prod.snd).mpr h
    refine ⟨fun t => (g t, 0, 0), fun v => ?_⟩
    exact ((congrArg (· + (0 : F)) (sub_zero _)).trans (add_zero _)).trans (congrFun hg v).symm

/-- Jointly the two local tests at identical u and z are precisely the
actual global repair test, independently of the free variable h. -/
theorem simultaneous (x y u h z w : F) :
    Pass true x y Set.univ (u,h,z,w) ↔ u + z = x ∧ u - z + w = y := by
  simp [Pass]

/-- In the enlarged scope, the explicit answer gives the actual
operation on every edge, with the original mandatory edges unchanged. -/
theorem restored (x y : F) (d : Edge (Quiver.SingleObj Name)) (t : F) :
    (show F ≃ᵃ[F] F from
      ((answers true x y {c}).symm ⟨(x,0,0,y-x), concrete x y⟩).op d) t =
      corrected true x y x 0 0 (y-x) d t :=
  restore true x y {c} _ d t

end SHIGURE.Ariadne.Network.Readings
