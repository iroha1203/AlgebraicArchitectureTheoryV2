import Formal.SHIGURE.Part4.Ariadne.ActiveExample
import Formal.SHIGURE.Part4.Ariadne.ActiveComparison
import Formal.SHIGURE.Part4.Ariadne.ActiveRegular

/-! # Nontrivial comparisons of changes from the empty source in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- The empty action model has a unique state arrow to this regular model. -/
theorem unique_state (f : Active.initialModel (frame (1 : G)) ⟶ identityModel G) :
    f = Active.state (identityModel G) :=
  Active.eq_state f

/-- The identity operations have zero edge parameters. -/
theorem identity_parameters :
    ActionData.regularEquiv (selection G) ⟨(identityData G).op, identity_equivariant G⟩ = 0 := rfl

/-- A simultaneous translation on the two named loops. -/
def shiftMap (g : G) :
    RegularMap (selection G) (identityData G).op (identityData G).op where
  app x b := b + coordinate x g
  equivariant _ _ _ := add_assoc _ _ _
  square _ _ := rfl

/-- The translation really gives an isomorphism of primitive models. -/
def shiftIso (g : G) : identityModel G ≅ identityModel G :=
  RegularMap.modelIso (identity_equivariant G) (identity_laws G)
    (identity_equivariant G) (identity_laws G) (shiftMap G g)

/-- The state square still commutes when the target comparison is nonidentity. -/
theorem shift_square (g : G) :
    Active.state (identityModel G) ≫ (shiftIso G g).hom = Active.state (identityModel G) :=
  Active.state_comp _

/-- A nonzero translation is visible at the origin despite uniqueness of the state arrow. -/
theorem shift_ne (g : G) (hg : g ≠ 1) : shiftIso G g ≠ Iso.refl (identityModel G) := by
  intro h
  have e := congrArg (fun f : identityModel G ≅ identityModel G =>
    f.hom.app vertex (0 : (selection G).A vertex)) h
  change (0 : (selection G).A vertex) + coordinate vertex g = 0 at e
  rw [zero_add] at e
  exact hg (congrArg ((selection G).act (x := vertex)) e)

end SHIGURE.Ariadne.ReferenceExample
