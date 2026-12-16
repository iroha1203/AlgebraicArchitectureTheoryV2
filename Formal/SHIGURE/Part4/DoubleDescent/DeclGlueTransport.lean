import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsData

/-! # Transport on the carriers of one declaration in Theorem 10.3

## Implementation notes

Transport concerns a single field. No map of whole models and no
compatibility with covers is part of this input. Nor do we require
transport to be strictly functorial. Different presentations of a domain
may use isomorphic subobjects. Both directions of preservation suffice.
-/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P}

/-- An interpretation can be moved across isomorphisms of its own supporting sorts. -/
structure Transport (R : Rules.{u,v,w,t} P C) where
  /-- Interpret the declaration on the new carriers. -/
  move (d : Declaration P) {X Y : Family C (scope d)}
    (e : ∀ s h, X s h ≅ Y s h) (a : (R d).Value X) : (R d).Value Y
  /-- The change of carriers preserves the original interpretation. -/
  forward (d : Declaration P) {X Y : Family C (scope d)}
    (e : ∀ s h, X s h ≅ Y s h) (a : (R d).Value X) :
    (R d).Pres a (move d e a) (fun s h => (e s h).hom)
  /-- The inverse change of carriers also preserves it. -/
  backward (d : Declaration P) {X Y : Family C (scope d)}
    (e : ∀ s h, X s h ≅ Y s h) (a : (R d).Value X) :
    (R d).Pres (move d e a) a (fun s h => (e s h).inv)

end SHIGURE.DeclFields
