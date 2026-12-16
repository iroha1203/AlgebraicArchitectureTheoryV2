import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalDetection
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalRules

/-! # Domains and interpretation under restriction in Definition 10.7

## Implementation notes

Parameters that are records move by restriction. A substitution
acts on the shape and is kept, with only its universe lift changed.
State the equations across independent universes first. The final
specialization has the common data universe required by RuleMap.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
variable (R : A ⥤ B)

/-- Transport of the two kinds of parameters of Definition 8.1. -/
def move (J : Type i) [Category.{j} J] :
    (r : Bool) → Parameter J A r → Parameter J B r
  | false, p => (DiagramDescent.diagrams J R).obj p
  | true, p => ULift.up p.down

/-- Substitution, including composition of edges, commutes with restriction. -/
theorem result_comm (r : Bool) (p : Parameter J A r) (x : Fin (shape.arity r) → Record J A) :
    (DiagramDescent.diagrams J R).obj (result r p x) =
      result r (move R J r p) (fun i => (DiagramDescent.diagrams J R).obj (x i)) := by
  cases r
  · rfl
  · exact congrArg Core.mk (Functor.assoc p.down (x ⟨0, by decide⟩).of R)

variable (H : Tests J) [R.IsEquivalence] (P : J → ObjectProperty A) (Q : J → ObjectProperty B)
  (detect : ∀ j X, P j X ↔ Q j (R.obj X))

include detect in
/-- The primitive application domain is preserved and reflected. -/
theorem domain (r : Bool) (p : Parameter J A r) (x : Fin (shape.arity r) → Record J A) :
    (p, x) ∈ (rules H P).domain r ↔
      (move R J r p, fun i => (DiagramDescent.diagrams J R).obj (x i)) ∈
        (rules H Q).domain r := by
  have e := test H R P Q detect (result r p x)
  rw [result_comm] at e
  exact e

/-- Same-universe restrictions act on typed expressions by the Chapter 8 rule map. -/
def ruleMap {B' : Type u} [Category.{v} B'] (R' : A ⥤ B') [R'.IsEquivalence]
    (Q' : J → ObjectProperty B') (h : ∀ j X, P j X ↔ Q' j (R'.obj X)) :
    RuleMap (rules H P) (rules H Q') where
  onData _ := (DiagramDescent.diagrams J R').obj
  onParameter := move R' J
  domain_mem r x := (domain R' H P Q' h r x.val.1 x.val.2).mp x.property
  interpret_comm r x := result_comm R' r x.val.1 x.val.2

end SHIGURE.PrimitiveLocal
