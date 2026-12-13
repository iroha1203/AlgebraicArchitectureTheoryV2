import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticLawTree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily

/-! # Closed contexts with separately named polynomial Laws

The two coordinates select original declarations and additional Law names.
A selected name needs its own primitive support and all leaves of its chosen
translation at every outgoing arrow. These checks precede the model construction.
-/

universe u j v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory SemanticChanges DeclarationContext

variable {J : Type j} [Category.{v} J]

/-- The additional declarations and the fixed trees used by their translations. -/
structure ContextEquations (k : Type u) (D : SetTheory.ChosenInterpretations.{u} J) where
  Name : J → Type u
  law (i : J) : Name i → ArithmeticEquation k (D.presentation i).signature
  tree : ∀ {i t : J}, (i ⟶ t) → Name i → LawTree k (Name t) (D.presentation t)

namespace ContextEquations

variable {k : Type u} {D : SetTheory.ChosenInterpretations.{u} J} (L : ContextEquations k D)

/-- Closure uses the original comparison trees in the first coordinate and
the exact named leaves of each additional derivation in the second. -/
def Closed (C : D.ClosedContextFamily) (S : ∀ i, Set (L.Name i)) : Prop :=
  (∀ i, ∀ a ∈ S i, ArithmeticSupport.support (L.law i a) ≤ C.val i) ∧
    ∀ {i t : J} (f : i ⟶ t), ∀ a ∈ S i, (L.tree f a).uses ⊆ S t ∧
      (L.tree f a).primitives ⊆ (C.val t).declarations

/-- Componentwise inclusions can change just the Law coordinate. -/
abbrev Context :=
  {p : D.ClosedContextFamily × (∀ i, Set (L.Name i)) // L.Closed p.1 p.2}

/-- Projection retains the original chosen representatives and their supports. -/
abbrev base (C : L.Context) : D.ClosedContextFamily := C.val.1

/-- The original declarations are included under any enlarged context. -/
theorem leBase {C E : L.Context} (e : C ≤ E) : L.base C ≤ L.base E := e.1

/-- Setting 7.1 context functor. Monotonicity of the underlying selection lets the original
restriction diagram ignore the extra arithmetic Law names. -/
def projection : L.Context ⥤ D.ClosedContextFamily where
  obj := L.base
  map e := homOfLE (L.leBase (leOfHom e))

/-- Forget all extra equations while retaining the entire original context. -/
def empty (C : D.ClosedContextFamily) : L.Context :=
  ⟨⟨C, fun _ => ∅⟩, fun _ _ ha => False.elim ha, fun _ _ ha => False.elim ha⟩

/-- Setting 7.1 context helper. Keeping the same declarations and choosing no extra Laws gives a
canonical inclusion for comparison with each selection. -/
theorem empty_le (C : L.Context) : L.empty (L.base C) ≤ C :=
  ⟨le_rfl, fun _ => Set.empty_subset _⟩

/-- The actual names selected at a given index, including coincident equations. -/
abbrev index (C : L.Context) (i : J) := ↥(C.val.2 i)

/-- Read a selected Law in its own restricted signature. -/
def equation (C : L.Context) (i : J) (a : L.index C i) :
    ArithmeticEquation k (Selected.signature ((L.base C).val i)) :=
  ArithmeticSupport.select (L.law i a.val)
    ((ArithmeticSupport.support_le_iff _).mp (C.property.1 i a.val a.property))

/-- Inclusion transports a name without choosing a different name for the same equation. -/
def retain {C E : L.Context} (e : C ≤ E) (i : J) (a : L.index C i) : L.index E i :=
  ⟨a.val, e.2 i a.property⟩

end ContextEquations
end SHIGURE.PolynomialRealizations
