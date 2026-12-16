import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalData

/-! # Evaluation and substitution on diagram records in Definition 8.1

## Implementation notes

A nullary rule reads a parameter record. A unary rule substitutes paths,
including composite paths, for the declarations of the diagram. The
parameter of a substitution is an endofunctor, so the interpretation
respects identities and composition. Both rules test the same primitive
conditions on the prospective result. A parameter need not be allowed.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]

/-- One output sort, a nullary parameter and unary substitution. -/
def shape : RuleShape where
  TypeName := Unit
  outputType := ()
  Rule := Bool
  arity b := if b then 1 else 0
  inputType _ _ := ()
  resultType _ := ()

/-- The parameter for each rule, placed in the universe of the diagram records. -/
def Parameter (J : Type i) [Category.{j} J] (A : Type u) [Category.{v} A] :
    Bool → Type (max i j u v)
  | false => Record J A
  | true => ULift.{max u v} (J ⥤ J)

/-- First form the raw output of each rule, prior to testing the domain. -/
def result : (r : Bool) → Parameter J A r →
    (Fin (shape.arity r) → Record J A) → Record J A
  | false, p, _ => p
  | true, p, x => ⟨p.down ⋙ (x ⟨0, by decide⟩).of⟩

variable (H : Tests J) (P : J → ObjectProperty A)

/-- Primitive domains use the predicate on the evaluated diagram, independent
of any syntax or of any reachability claim. -/
def rules : RuleData shape where
  Data _ := Record J A
  Parameter := Parameter J A
  domain r := {x | accepts H P (result r x.1 x.2)}
  interpret r x := result r x.val.1 x.val.2

/-- The semantic subset of Definition 8.1 is specified on all raw records. -/
def admissible : AdmissibleData (rules H P) := fun _ => {X | accepts H P X}

/-- The soundness condition of Proposition 8.2 holds also for nullary rules. -/
theorem sound : LocallySound (rules H P) (admissible H P) :=
  fun _ _ _ hd _ => hd

end SHIGURE.PrimitiveLocal
