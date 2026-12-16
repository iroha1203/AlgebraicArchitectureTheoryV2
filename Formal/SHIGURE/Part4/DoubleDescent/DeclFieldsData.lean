import Formal.SHIGURE.Part4.DoubleDescent.InclusionRead
import Formal.SHIGURE.Part1.ContextSupports

/-! # The declaration direction of Setting 10.1 with carrier objects in a category

## Implementation notes

Use the closed contexts of Chapter 3. The type of an interpretation is allowed
to depend on the carriers in the closure of the particular declaration, never
on the whole surrounding context. This gives literal restrictions without
supplying dummy carriers for absent sorts. A relation or domain can be specified
as part of the value of a declaration. The preservation condition may then
require factorization through a subobject. We separate this primitive layer
from imposed Laws and from the transport needed for object descent.
-/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]

/-- Least context retaining one declaration, including its dependencies. -/
abbrev scope (d : Declaration P) := closure {d}

/-- A declaration in a closed patch has its entire scope there. -/
theorem inside {d : Declaration P} {U : DeclarationContext P} (h : d ∈ U.declarations) :
    scope d ≤ U :=
  closure_le_iff.mpr (Set.singleton_subset_iff.mpr h)

/-- A carrier for each retained sort. -/
abbrev Family (C : Type v) (U : DeclarationContext P) :=
  ∀ s, Declaration.sort s ∈ U.declarations → C

/-- Morphisms are allowed to be noninvertible. -/
abbrev Maps {U : DeclarationContext P} (X Y : Family C U) :=
  ∀ s h, X s h ⟶ Y s h

/-- Restriction forgets declarations and keeps the selected carriers unchanged. -/
abbrev cut {U V : DeclarationContext P} (g : V ≤ U) (X : Family C U) : Family C V :=
  fun s h => X s (g h)

/-- The fields over one declaration and the condition for preserving them. -/
structure Field (C : Type v) [Category.{w} C] (d : Declaration P) where
  /-- Primitive interpretations using exactly the available carrier slots. -/
  Value : Family C (scope d) → Type t
  /-- Preserving the primitive along the indicated family of maps. -/
  Pres {X Y : Family C (scope d)} : Value X → Value Y → Maps X Y → Prop
  /-- Every value is preserved by the identity. -/
  identity {X} (a : Value X) : Pres a a (fun _ _ => 𝟙 _)
  /-- Preservation is closed under composition. -/
  compose {X Y Z} {a : Value X} {b : Value Y} {c : Value Z} {f : Maps X Y} {g : Maps Y Z} :
    Pres a b f → Pres b c g → Pres a c (fun s h => f s h ≫ g s h)

/-- One kind of primitive interpretation for each declaration. -/
abbrev Rules (P : PrimitivePresentation.{u}) (C : Type v) [Category.{w} C] :=
  ∀ d : Declaration P, Field.{u,v,w,t} C d

variable (R : Rules.{u,v,w,t} P C)

/-- A structure before imposing Law conditions. -/
structure Model (U : DeclarationContext P) where
  /-- The actual selected objects of the carrier category. -/
  carrier : Family C U
  /-- One interpretation of each retained primitive on its required carriers. -/
  value (d : Declaration P) (h : d ∈ U.declarations) : (R d).Value (cut (inside h) carrier)

variable {R} {U V W : DeclarationContext P}

/-- Structure maps have no extra components beyond their action on sorts. -/
structure Hom (A B : Model R U) where
  /-- A map on each retained sort. -/
  app : Maps A.carrier B.carrier
  /-- All primitive preservation equations, each on its own carrier scope. -/
  pres (d : Declaration P) (h : d ∈ U.declarations) :
    (R d).Pres (A.value d h) (B.value d h) (fun s k => app s (inside h k))

/-- Equality is tested on the retained sorts. -/
@[ext] theorem hom_ext {A B : Model R U} {f g : Hom A B}
    (h : ∀ s k, f.app s k = g.app s k) : f = g := by
  cases f
  cases g
  congr
  exact funext fun s => funext (h s)

/-- Composition and identities act on the actual carrier maps. -/
instance category : Category (Model R U) where
  Hom := Hom
  id A := ⟨fun _ _ => 𝟙 _, fun d h => (R d).identity (A.value d h)⟩
  comp f g := ⟨fun s k => f.app s k ≫ g.app s k,
    fun d h => (R d).compose (f.pres d h) (g.pres d h)⟩
  id_comp _ := hom_ext fun _ _ => Category.id_comp _
  comp_id _ := hom_ext fun _ _ => Category.comp_id _
  assoc _ _ _ := hom_ext fun _ _ => Category.assoc _ _ _

/-- Read one retained carrier and its arrow. -/
def atSort (s : P.signature.SortType) (k : Declaration.sort s ∈ U.declarations) :
    Model R U ⥤ C where
  obj A := A.carrier s k
  map f := f.app s k

end SHIGURE.DeclFields
