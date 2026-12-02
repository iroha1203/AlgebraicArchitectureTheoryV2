import Formal.SHIGURE.Part3.SemanticChanges.NativeTranslationPrograms
import Formal.SHIGURE.Part3.SemanticChanges.FixedRelationRepresentativeExample

/-!
# Meaning of individual positive translation programs

A denotation is derived for the written formula in a predicate order.
Only constructors used by that formula require the relevant bounds or
existential image. In particular an interpretation does not have to
provide conjunctions and existential images for every unrelated input.
-/

open CategoryTheory

universe u v

namespace SHIGURE.SemanticChanges

/-- The predicate orders of a realization, its primitive atoms at their actual
variable positions, and weakening along a context projection. -/
structure ProgramPredicateFiber (S : Signature.{u}) where
  Predicate : List S.SortType → Type v
  order (Γ) : Preorder (Predicate Γ)
  atom {Γ} : Atomic S Γ → Predicate Γ
  weaken {Γ} (s : S.SortType) : Predicate Γ → Predicate (s :: Γ)

attribute [instance] ProgramPredicateFiber.order

variable {S : Signature.{u}} (F : ProgramPredicateFiber.{u,v} S)

/-- Formation of the positive syntax interpreted by its order-theoretic
operations. At disjunction and existential nodes the order is the actual
mode's predicate order, including local predicates in a sheaf realization. -/
inductive ProgramPredicateDenotes : {Γ : List S.SortType} → Formula S Γ → F.Predicate Γ → Prop
  | atom {Γ} (a : Atomic S Γ) : ProgramPredicateDenotes (Formula.atom a) (F.atom a)
  | truth {Γ} (p : F.Predicate Γ) (top : ∀ q, q ≤ p) : ProgramPredicateDenotes .truth p
  | falsehood {Γ} (p : F.Predicate Γ) (bot : ∀ q, p ≤ q) : ProgramPredicateDenotes .falsehood p
  | conj {Γ} {φ ψ : Formula S Γ} {p q r : F.Predicate Γ}
      (left : ProgramPredicateDenotes φ p) (right : ProgramPredicateDenotes ψ q)
      (fst : r ≤ p) (snd : r ≤ q) (greatest : ∀ t, t ≤ p → t ≤ q → t ≤ r) :
      ProgramPredicateDenotes (.conj φ ψ) r
  | disj {Γ} {φ ψ : Formula S Γ} {p q r : F.Predicate Γ}
      (left : ProgramPredicateDenotes φ p) (right : ProgramPredicateDenotes ψ q)
      (inl : p ≤ r) (inr : q ≤ r) (least : ∀ t, p ≤ t → q ≤ t → r ≤ t) :
      ProgramPredicateDenotes (.disj φ ψ) r
  | ex {Γ s} {φ : Formula S (s :: Γ)} {p : F.Predicate (s :: Γ)} {q : F.Predicate Γ}
      (body : ProgramPredicateDenotes φ p) (image : ∀ r, q ≤ r ↔ p ≤ F.weaken s r) :
      ProgramPredicateDenotes (.ex φ) q

/-- Concrete predicate fibers of the native realization use actual sets of
assignments and the four primitive atom clauses of Part I. -/
def nativePredicateFiber (A : Structure S) : ProgramPredicateFiber S where
  Predicate Γ := Set (Assignment A.carrier Γ)
  order _ := inferInstance
  atom a := {x | a.Holds A x}
  weaken _ p := {x | x.tail ∈ p}

/-- Every native formula has its genuine native denotation, including
existential witnesses at the newly bound sort. -/
theorem nativePredicateDenotes (A : Structure S) {Γ} (φ : Formula S Γ) :
    ProgramPredicateDenotes (nativePredicateFiber A) φ {x | φ.Holds A x} := by
  induction φ with
  | atom a => exact .atom a
  | truth => exact .truth _ (fun _ _ _ => True.intro)
  | falsehood => exact .falsehood _ (fun _ _ h => False.elim h)
  | conj _ _ hp hq =>
    exact .conj hp hq (fun _ h => h.1) (fun _ h => h.2)
      (fun _ h k x hx => ⟨h hx, k hx⟩)
  | disj _ _ hp hq =>
    exact .disj hp hq (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      (fun _ h k x hx => hx.elim (fun a => h a) (fun b => k b))
  | ex p hp =>
    apply ProgramPredicateDenotes.ex hp
    intro r
    constructor
    · intro h x hx
      apply h
      refine ⟨x.head, ?_⟩
      simpa only [Assignment.cons_head_tail] using hx
    · intro h x hx
      obtain ⟨a, ha⟩ := hx
      exact h (show p.Holds A (Assignment.cons a x) from ha)

/-- For a fixed atom, the conjunction cannot enlarge its interpretation. -/
theorem duplicateAtom_le {Γ} (a : Atomic S Γ) {p : F.Predicate Γ}
    (d : ProgramPredicateDenotes F ((Formula.atom a).conj (.atom a)) p) :
    p ≤ F.atom a := by
  cases d with
  | conj left _ fst _ _ =>
    cases left
    exact fst

namespace GenuineProgramExample

open FixedRelationRepresentativeExample

/-- A nonempty carrier carrying the empty unary relation. -/
def emptyUnary : Structure signature where
  carrier _ := Unit
  total n := nomatch n
  relation _ := ∅
  partialDomain n := nomatch n
  partialValue n := nomatch n
  quantity n := nomatch n

/-- The chosen representative is accepted with its original positive meaning. -/
theorem duplicate_native :
    ProgramPredicateDenotes (nativePredicateFiber emptyUnary) (duplicate.translation.relation ())
      {x | (duplicate.translation.relation ()).Holds emptyUnary x} :=
  nativePredicateDenotes _ _

/-- Keeping the correct primitive atom and evaluating its conjunction as
the full singleton relation violates the conjunction formation rule. -/
theorem duplicate_not_full :
    ¬ ProgramPredicateDenotes (nativePredicateFiber emptyUnary) (duplicate.translation.relation ())
      (Set.univ : Set (Assignment emptyUnary.carrier [()])) := by
  intro d
  let x : Assignment emptyUnary.carrier [()] := .cons () .empty
  have h := duplicateAtom_le (nativePredicateFiber emptyUnary) _ d
  exact h (show x ∈ (Set.univ : Set (Assignment emptyUnary.carrier [()])) from Set.mem_univ _)

end GenuineProgramExample

end SHIGURE.SemanticChanges
