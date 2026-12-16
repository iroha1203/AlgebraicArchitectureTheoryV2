import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsRestriction
import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverReferences

/-! # Conditions on the joint supports of Setting 10.1 -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P}
universe r

/-- A condition inspects the reduct to the closure of its references.
The test can thus use many operations or a witness and its parameters together. -/
structure Condition (R : Rules.{u,v,w,t} P C) where
  /-- The names read at once. -/
  refs : Set (Declaration P)
  /-- The test on their dependency closure. -/
  test : ObjectProperty (Model R (closure refs))
  /-- Isomorphic interpretations give the same answer. -/
  invariant {A B} (e : A ≅ B) : test A → test B

variable {R} {J : Type r} (L : J → Condition R)

/-- Require every test whose complete support occurs in this context. -/
def accepts (U : DeclarationContext P) : ObjectProperty (Model R U) :=
  fun A => ∀ j (h : closure (L j).refs ≤ U), (L j).test ((res R h).obj A)

/-- Impose the same tests on every member of the descent datum. -/
def acceptsLocally (K : DeclarationCover U) : ObjectProperty (Inclusion.Data (presheaf R) K.piece) :=
  fun D => ∀ i, accepts L (K.piece i) (D.obj i)

end SHIGURE.DeclFields
