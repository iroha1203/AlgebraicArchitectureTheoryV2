import Formal.SHIGURE.Part3.QuotientsSymmetry.HolonomyWitnesses

/-! # The actual domain and image of a named step in Example 9.16

## Implementation notes

This API test uses the outward edge of the two-cycle because its state map
is the identity. The other Boolean output gives a different point in the
same target fiber.
-/

namespace SHIGURE.Holonomy.TwoCycle

open CategoryTheory

/-- API example for Example 9.16. On the outward edge the Boolean state is unchanged. Testing the
opposite output detects that the edge graph is genuinely restrictive. -/
theorem outward_step_pair :
    let e : false ⟶ true := ⟨rfl⟩
    Step model e ⟨false, false⟩ ⟨true, false⟩ ∧
      ¬ Step model e ⟨false, false⟩ ⟨true, true⟩ := by
  intro e
  refine ⟨⟨false, rfl, rfl⟩, ?_⟩
  rintro ⟨z, h, h'⟩
  have a : false = z := eq_of_heq (Sigma.mk.inj h).2
  have b : true = z := eq_of_heq (Sigma.mk.inj h').2
  cases b.trans a.symm

end SHIGURE.Holonomy.TwoCycle
