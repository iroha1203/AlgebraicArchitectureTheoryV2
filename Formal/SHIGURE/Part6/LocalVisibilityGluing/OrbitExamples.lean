import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples
import Formal.SHIGURE.Part6.LocalVisibilityGluing.RuleOrbit

/-! # Distinct starting objects can destroy visibility

Setting 20.18. Two nullary applications are independently admissible.
Every source admits only its own target. The constant reading determines
the target at either source, but ceases to do so if both sources are mixed.
-/

namespace SHIGURE.LocalVisibility.OrbitExamples

open ConstrainedChanges ConstrainedChanges.Examples

/-- A closed application indexed by the Boolean source returns its
identity change. -/
@[simps]
def identities : RuleData nullaryRuleShape where
  Data _ := Bool × Bool
  Parameter _ := Bool
  domain _ := Set.univ
  interpret _ p := (p.val.1, p.val.1)

/-- The independent semantic condition admits exactly the diagonal. -/
abbrev allowed : AdmissibleData identities :=
  fun _ => {y | y.1 = y.2}

/-- The diagonal condition holds for every defined application. -/
theorem sound : LocallySound identities allowed := by
  intro _ _ _ _ _
  rfl

/-- Each of the two records is the result of an actual rule expression. -/
theorem evaluated (b : Bool) :
    ∃ a : RuleExpr identities nullaryRuleShape.outputType, RuleEvaluates a (b, b) := by
  let args : (i : Fin (nullaryRuleShape.arity PUnit.unit)) →
    RuleExpr identities (nullaryRuleShape.inputType PUnit.unit i) := fun i => Fin.elim0 i
  exact ⟨.app PUnit.unit b args, RuleEvaluates.app (R := identities) PUnit.unit b args (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (Set.mem_univ _)⟩

/-- The orbit at either base consists of that base alone. -/
theorem orbit_eq (b : Bool) :
    ruleOrbit identities allowed Prod.fst Prod.snd b = {b} := by
  ext x
  rw [mem_ruleOrbit]
  constructor
  · rintro ⟨y, hy, hs, ht, _⟩
    exact ht.symm.trans ((show y.fst = y.snd from hy).symm.trans hs)
  · rintro (rfl : x = b)
    exact ⟨_, rfl, rfl, rfl, evaluated x⟩

/-- No output from the other source can obstruct this factorization. -/
theorem fixed_visible (b : Bool) :
    Visible (fun _ : ruleOrbit identities allowed Prod.fst Prod.snd b => ())
      (fun x => x.val) := by
  rw [visible_iff]
  intro x y _
  have eq (a : ruleOrbit identities allowed Prod.fst Prod.snd b) : a.val = b := by
    exact (Set.ext_iff.mp (orbit_eq b) a.val).mp a.property
  exact (eq x).trans (eq y).symm

/-- Combining all sound outputs would give the wrong test. -/
theorem mixed_hidden :
    ¬ Visible (fun _ : ruleTargets identities Prod.snd => ()) (fun x => x.val) := by
  have mem (b : Bool) : b ∈ ruleTargets identities Prod.snd := by
    obtain ⟨a, ha⟩ := evaluated b
    exact (mem_ruleTargets _ _ _).mpr ⟨a, _, ha, rfl⟩
  exact not_visible_of_pair (x := ⟨false, mem false⟩) (y := ⟨true, mem true⟩)
    rfl Bool.false_ne_true

/-- Dropping admissibility would introduce a spurious object even at
the correct source. -/
theorem rejected (b : Bool) :
    ruleOrbit identities (fun _ => ∅) Prod.fst Prod.snd b = ∅ := by
  ext x
  rw [mem_ruleOrbit]
  simp

end SHIGURE.LocalVisibility.OrbitExamples
