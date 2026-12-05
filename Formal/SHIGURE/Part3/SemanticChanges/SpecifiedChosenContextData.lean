import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDeclarationContexts

/-! # Original chosen representatives with specified relations and partial values

The total programs and their written trees induce the existing tensor chosen
family. Relation and partial names remain separate primitive data. Closure
retains those names as well as every original comparison tree.
-/

open CategoryTheory
universe u j h x
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.Specified

/-- The original representatives, written comparisons, and independently indexed identifications. -/
structure ChosenContextInterpretations (k : Type u) [CommRing k]
    (J : Type j) [Category.{h} J] where
  /-- The specified-domain presentation at each original index. -/
  presentation : J → Presentation k
  /-- The original representative of each theory arrow. -/
  rep {i m : J} : (i ⟶ m) → Interpretation (presentation i) (presentation m)
  /-- The original unit comparison, including its written program trees. -/
  unit (i : J) : Comparison (rep (𝟙 i)) (Interpretation.id (presentation i))
  /-- The original composition comparison, including its written program trees. -/
  composition {i m n : J} (f : i ⟶ m) (g : m ⟶ n) :
    Comparison (rep (f ≫ g)) ((rep g).comp (rep f))
  /-- The original identification index type, without an emptiness restriction. -/
  identificationIndex : Type x
  /-- The original source index of an identification. -/
  identificationSource : identificationIndex → J
  /-- The original target index of an identification. -/
  identificationTarget : identificationIndex → J
  /-- The first original representative in each identification. -/
  identificationLeft (a : identificationIndex) :
    Interpretation (presentation (identificationSource a)) (presentation (identificationTarget a))
  /-- The second original representative in each identification. -/
  identificationRight (a : identificationIndex) :
    Interpretation (presentation (identificationSource a)) (presentation (identificationTarget a))
  /-- Its actual comparison trees and relation/partial name equalities. -/
  identification (a : identificationIndex) :
    Comparison (identificationLeft a) (identificationRight a)

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  (D : ChosenContextInterpretations.{u,j,h,x} k J)

/-- Forgetting the added diagram names gives the existing total-program chosen family. -/
def ChosenContextInterpretations.totalChosen : TensorTheory.ChosenInterpretations k J where
  presentation i := (D.presentation i).totalTheory
  rep f := (D.rep f).program
  unit i := (D.unit i).program
  composition f g := (D.composition f g).program

/-- A context family retains the original program trees and all translated diagram names. -/
structure ChosenContextInterpretations.Closed (U : ∀ i, Context (D.presentation i)) : Prop where
  /-- Every actual representative retains its programs, relations and partial names. -/
  representative {i m : J} (f : i ⟶ m) : Supported (D.rep f) (U i) (U m)
  /-- The original unit trees use only retained declarations. -/
  unit (i : J) : ComparisonSupported (D.unit i).program (U i).total (U i).total
  /-- The original compositor trees use only retained declarations. -/
  composition {i m n : J} (f : i ⟶ m) (g : m ⟶ n) :
    ComparisonSupported (D.composition f g).program (U i).total (U n).total
  /-- The first representative of each original identification retains its diagram names. -/
  identificationLeft (a : D.identificationIndex) :
    Supported (D.identificationLeft a) (U (D.identificationSource a)) (U (D.identificationTarget a))
  /-- The second representative of each original identification retains its diagram names. -/
  identificationRight (a : D.identificationIndex) :
    Supported (D.identificationRight a) (U (D.identificationSource a)) (U (D.identificationTarget a))
  /-- Every originally chosen identification tree uses retained total declarations. -/
  identification (a : D.identificationIndex) :
    ComparisonSupported (D.identification a).program
      (U (D.identificationSource a)).total (U (D.identificationTarget a)).total

/-- The existing total chosen-family restriction consumes precisely the original program support. -/
theorem ChosenContextInterpretations.Closed.total {U : ∀ i, Context (D.presentation i)}
    (closed : D.Closed U) : D.totalChosen.Closed (fun i => (U i).total) where
  representative f := (closed.representative f).programs
  unit i := closed.unit i
  composition f g := closed.composition f g

/-- All admissible original context families, before constructing any semantic transport. -/
abbrev ChosenContextInterpretations.ContextFamily :=
  {U : ∀ i, Context (D.presentation i) // D.Closed U}

/-- Inclusion compares each actual context in the original indexed family. -/
instance : Preorder D.ContextFamily := Preorder.lift Subtype.val

end SHIGURE.SemanticChanges.TensorTheory.Specified
