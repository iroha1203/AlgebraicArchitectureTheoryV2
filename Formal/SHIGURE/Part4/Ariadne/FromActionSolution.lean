import Formal.SHIGURE.Part4.Ariadne.FromActionData
import Formal.SHIGURE.Part4.Ariadne.RepairInverse

/-! # From admissible action records to solutions in Proposition 11.5a

## Implementation notes

Reading the origins is fully faithful for every type of presentation labels.
Only the construction of a preimage for each solution uses a label. This
allows labels to vary independently at the endpoints of a comparison.
-/

noncomputable section
namespace SHIGURE.Ariadne.ActionRule
open CategoryTheory Quiver ActionData
attribute [local instance] output
universe u v w t i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {Base : Type i} [Category.{j} Base] {D : Type m} [Category.{n} D]
  {p : E ⥤ Base} {q : Base ⥤ D} {X : V → E}
  {K : Cells V} {R : Selection p q X} {L : Layout K} {S : Set L.Candidate}
  {H : Frame K R} {W : Type s}

/-- The full comparison functions correspond bijectively to scoped translations. -/
def solveHomEquiv (A B : Adm H L S W) :
    (A ⟶ B) ≃ ((accepted A).solution ⟶ (accepted B).solution) :=
  (comparisonEquiv A B).trans (RegularMap.comparisonEquiv (accepted A) (accepted B))

/-- Read the operation and comparison coordinates at the respective origins. -/
def solve (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (W : Type s) :
    Adm H L S W ⥤ Solution H L S where
  obj A := (accepted A).solution
  map {A B} f := solveHomEquiv A B f
  map_id _ := Translation.ext (Subtype.ext rfl)
  map_comp {A B C} f g := by
    apply Translation.ext
    apply Subtype.ext
    funext x
    exact (comparisonEquiv B C g).val.translation x ((comparisonEquiv A B f).val.offset x)

/-- The solution recovers the entire family of named operations. -/
theorem solve_obj_op (A : Adm H L S W) :
    affine R ((solve H L S W).obj A).h.val = A.obj.op :=
  (accepted A).restore

/-- Recover every value of the original comparison from the extracted translation. -/
theorem solve_map_app {A B : Adm H L S W} (f : A ⟶ B) (x : V) (b : R.A x) :
    (comparisonEquiv A B f).val.app x b = b + ((solve H L S W).map f).b.val x :=
  (comparisonEquiv A B f).val.translation x b

/-- Realize a solution by its affine operations with any chosen presentation label. -/
def affineRecord (w : W) (a : Solution H L S) : Adm H L S W :=
  ⟨⟨affine R a.h.val, w⟩, allowed_affine a⟩

/-- Reading the realized operations returns the chosen solution exactly. -/
theorem solve_affineRecord (w : W) (a : Solution H L S) :
    (solve H L S W).obj (affineRecord w a) = a :=
  solution_affine a

/-- Any label supplies representatives, giving the equivalence of Proposition 11.5a
without choosing a solution to the face equations. -/
theorem solve_isEquivalence (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (w : W) :
    (solve H L S W).IsEquivalence where
  full := ⟨fun {A B} => (solveHomEquiv A B).surjective⟩
  faithful := ⟨fun {A B} => (solveHomEquiv A B).injective⟩
  essSurj := ⟨fun a => ⟨affineRecord w a, ⟨eqToIso (solve_affineRecord w a)⟩⟩⟩

end SHIGURE.Ariadne.ActionRule
