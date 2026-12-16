import Formal.SHIGURE.Part1.ContextOrdinaryDescent
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsData

/-! # Declaration-wise fixed conditions in Proposition 10.10

## Implementation notes

Use the ordinary Chapter 2 models of the selected theories. A test at a
declaration sees its entire dependency closure. Neither object tests nor
map tests have to be invariant under isomorphism. The strict restriction
identities, including those for maps with dependent endpoints, suffice.
-/

noncomputable section
namespace SHIGURE.StrictMatching
open CategoryTheory DeclarationContext
open DeclFields (scope inside)
universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- The ordinary models with exactly the named symbols in this context. -/
abbrev Native (U : DeclarationContext P) := Model (Selected.theory U)

/-- Tests may fix actual interpretations and components, including those of witnesses. -/
structure Tests (P : PrimitivePresentation.{u}) where
  /-- A fixed condition on the interpretation of a retained declaration. -/
  obj (d : Declaration P) : Native (scope d) → Prop
  /-- A fixed condition on the actual restricted arrow at the same declaration. -/
  map (d : Declaration P) {X Y : Native (scope d)} : (X ⟶ Y) → Prop

variable (T : Tests P)

/-- All the object tests visible in this context. -/
def fixed (X : Native U) : Prop :=
  ∀ d (h : d ∈ U.declarations), T.obj d ((Selected.modelRestriction (inside h)).obj X)

/-- All the component tests visible in this context. -/
def fixedMap {X Y : Native U} (f : X ⟶ Y) : Prop :=
  ∀ d (h : d ∈ U.declarations), T.map d ((Selected.modelRestriction (inside h)).map f)

/-- Read a fixed interpretation in a smaller context. -/
theorem cut (a : V ≤ U) {X : Native U} (h : fixed T X) :
    fixed T ((Selected.modelRestriction a).obj X) := by
  intro d e
  have k := h d (a e)
  rw [← Selected.modelRestriction_comp a (inside e)] at k
  exact k

/-- The strict identity of restriction functors transports both endpoints and the map. -/
theorem cut_map (a : V ≤ U) {X Y : Native U} {f : X ⟶ Y} (h : fixedMap T f) :
    fixedMap T ((Selected.modelRestriction a).map f) := by
  intro d e
  have k := h d (a e)
  rw [← Selected.modelRestriction_comp a (inside e)] at k
  exact k

end SHIGURE.StrictMatching
