import Formal.SHIGURE.Part3.QuotientsSymmetry.FinalBehavior
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Two-state witnesses for reachable models and their initial behaviors

In Proposition 9.26 an initial name selects a state, and the prescribed
behavior assigns observations to paths. The Boolean examples vary the set of
names and the prescribed observations independently. The actions from
Construction 9.25 leave each state fixed, so the empty path already distinguishes
the two states.
-/

open CategoryTheory

namespace SHIGURE.FinalBehavior.Examples

/-- A one-sort total model of Construction 9.25, observing the Boolean state itself. -/
def boolTotal : TotalModel (fun _ : Discrete PUnit.{1} => Bool) where
  State _ := Bool
  act _ x := x
  act_id _ _ := rfl
  act_comp _ _ _ := rfl
  observe _ x := x

/-- Proposition 9.26: naming both Boolean states generates the whole total model. -/
theorem boolTotal_reachable : TotalReachable (fun _ => Bool) boolTotal (fun _ a => a) := by
  intro s x
  exact ⟨s, x, 𝟙 s, rfl⟩

/-- Proposition 9.26: no path from the sole initial state `false` can reach `true`. -/
theorem boolTotal_not_reachable : ¬ TotalReachable (fun _ => Unit) boolTotal (fun _ _ => false) := by
  intro h
  obtain ⟨_, _, _, e⟩ := h (Discrete.mk PUnit.unit) true
  exact Bool.false_ne_true e

/-- Proposition 9.26: every path from an initial state reports its named Boolean value. -/
theorem boolTotal_realizes :
    TotalRealizes (fun _ => Bool) boolTotal (fun _ a => a) (fun _ a _ _ => a) := by
  intro _ _
  rfl

/-- Proposition 9.26: the initial state `false` disagrees with the constant `true`
behavior at the empty path. -/
theorem boolTotal_not_realizes :
    ¬ TotalRealizes (fun _ => Unit) boolTotal (fun _ _ => false) (fun _ _ _ _ => true) := by
  intro h
  let s := Discrete.mk PUnit.unit
  exact Bool.false_ne_true (congrFun (congrFun (h s ()) s) (𝟙 s))

/-- A one-sort partial model of Construction 9.25 with two observed states and enabled identity. -/
def boolPartial : PartialModel (fun _ : Discrete PUnit.{1} => Bool) where
  State _ := Bool
  act _ := PFun.id Bool
  act_id _ := rfl
  act_comp _ _ := (PFun.id_comp (PFun.id Bool)).symm
  observe _ x := x

/-- The prescribed partial behavior in Construction 9.25 enables every path and
reports the supplied Boolean on each enabled path. -/
def constantPartial (s : Discrete PUnit.{1}) (b : Bool) :
    PartialOmega (fun _ => Bool) s where
  domain _ := True
  id_mem := trivial
  prefix_closed _ _ _ := trivial
  value _ _ := b

/-- Proposition 9.26: naming both states generates the whole partial model by enabled paths. -/
theorem boolPartial_reachable : PartialReachable (fun _ => Bool) boolPartial (fun _ a => a) := by
  intro s x
  exact ⟨s, x, 𝟙 s, Part.mem_some x⟩

/-- Proposition 9.26: membership in an actual partial path result rules out reaching
`true` from the name for `false`. -/
theorem boolPartial_not_reachable : ¬ PartialReachable (fun _ => Unit) boolPartial (fun _ _ => false) := by
  intro h
  obtain ⟨_, _, _, hx⟩ := h (Discrete.mk PUnit.unit) true
  have e : true = false := Part.mem_some_iff.mp hx
  exact Bool.false_ne_true e.symm

/-- Proposition 9.26: the prescribed partial behavior gives exactly the domains and
observations of both named states. -/
theorem boolPartial_realizes :
    PartialRealizes (fun _ => Bool) boolPartial (fun _ a => a) constantPartial := by
  intro s a
  apply PartialOmega.ext
  · intro t f
    rfl
  · intro t f _ _
    rfl

/-- Proposition 9.26: the always-enabled behavior reporting `true` cannot realize
the name for `false`, as its value at the identity would be wrong. -/
theorem boolPartial_not_realizes :
    ¬ PartialRealizes (fun _ => Unit) boolPartial (fun _ _ => false)
      (fun s _ => constantPartial s true) := by
  intro h
  let s := Discrete.mk PUnit.unit
  exact Bool.false_ne_true
    (congrArg (fun b : PartialOmega (fun _ => Bool) s => b.value (𝟙 s) b.id_mem) (h s ()))

end SHIGURE.FinalBehavior.Examples
