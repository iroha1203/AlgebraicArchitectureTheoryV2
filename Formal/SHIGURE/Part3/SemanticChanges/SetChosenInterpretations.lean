import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestriction
import Formal.SHIGURE.Part1.ModelSemantics

/-! # Fixed representatives and their chosen comparison trees

The tree choices are primitive syntactic inputs. Closure reads their actual
supports; equivalence and the functor into the quotient theory category are
consequences.
-/

open CategoryTheory

universe u j h x

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}

/-- Both original derivations of every primitive comparison, with its actual sort transport. -/
structure ComparisonWitness (I K : Interpretation P.theory Q.theory) where
  sorts : I.onSort = K.onSort
  operation (op : Operation P.signature) :
    Derivation Q.theory ((sorts ▸ I.translation).operation op).graph
        (K.translation.operation op).graph ×
      Derivation Q.theory (K.translation.operation op).graph
        ((sorts ▸ I.translation).operation op).graph
  relation (r : P.signature.Rel) :
    Derivation Q.theory ((sorts ▸ I.translation).relation r) (K.translation.relation r) ×
      Derivation Q.theory (K.translation.relation r) ((sorts ▸ I.translation).relation r)
  partialDomain (p : P.signature.Partial) :
    Derivation Q.theory ((sorts ▸ I.translation).partialDomain p) (K.translation.partialDomain p) ×
      Derivation Q.theory (K.translation.partialDomain p) ((sorts ▸ I.translation).partialDomain p)

/-- Forget only the particular proof-tree choices to obtain the existing Part I equivalence. -/
theorem ComparisonWitness.equivalent {I K : Interpretation P.theory Q.theory}
    (w : ComparisonWitness I K) : I.Equivalent K :=
  ⟨w.sorts, (fun op => ⟨⟨(w.operation op).1⟩, ⟨(w.operation op).2⟩⟩),
    (fun r => ⟨⟨(w.relation r).1⟩, ⟨(w.relation r).2⟩⟩),
    (fun p => ⟨⟨(w.partialDomain p).1⟩, ⟨(w.partialDomain p).2⟩⟩)⟩

/-- Closure is tested on both original trees at each retained primitive. -/
structure ComparisonSupported {I K : Interpretation P.theory Q.theory}
    (w : ComparisonWitness I K) (U : DeclarationContext P) (V : DeclarationContext Q) : Prop where
  operation : ∀ op, Declaration.ofOperation op ∈ U.declarations →
    Declaration.derivation (w.operation op).1 ⊆ V.declarations ∧
      Declaration.derivation (w.operation op).2 ⊆ V.declarations
  relation : ∀ r, Declaration.relation r ∈ U.declarations →
    Declaration.derivation (w.relation r).1 ⊆ V.declarations ∧
      Declaration.derivation (w.relation r).2 ⊆ V.declarations
  partialDomain : ∀ p, Declaration.partialOp p ∈ U.declarations →
    Declaration.derivation (w.partialDomain p).1 ⊆ V.declarations ∧
      Declaration.derivation (w.partialDomain p).2 ⊆ V.declarations

/-- Fixed representatives and the original trees of all declared identifications, units and composites. -/
structure ChosenInterpretations (J : Type j) [Category.{h} J] where
  presentation : J → PrimitivePresentation.{u}
  rep : ∀ {i m : J}, (i ⟶ m) → Interpretation (presentation i).theory (presentation m).theory
  unit : ∀ i, ComparisonWitness (rep (𝟙 i)) (Interpretation.identity (presentation i).theory)
  composition : ∀ {i m n : J} (f : i ⟶ m) (g : m ⟶ n),
    ComparisonWitness (rep (f ≫ g)) ((rep g).comp (rep f))
  /-- The original index set of declared representative identifications. -/
  identificationIndex : Type x
  /-- The original source theory of each declared identification. -/
  identificationSource : identificationIndex → J
  /-- The original target theory of each declared identification. -/
  identificationTarget : identificationIndex → J
  /-- The first actual representative in the declared comparison. -/
  identificationLeft (a : identificationIndex) :
    Interpretation (presentation (identificationSource a)).theory
      (presentation (identificationTarget a)).theory
  /-- The second actual representative in the declared comparison. -/
  identificationRight (a : identificationIndex) :
    Interpretation (presentation (identificationSource a)).theory
      (presentation (identificationTarget a)).theory
  /-- The specifically chosen forward and backward derivations. -/
  identification (a : identificationIndex) :
    ComparisonWitness (identificationLeft a) (identificationRight a)

namespace ChosenInterpretations

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- The original representatives define the actual functor into the existing quotient category. -/
noncomputable def theoryFunctor : J ⥤ Theory.{u} where
  obj i := (D.presentation i).theory
  map f := Theory.ofInterpretation (D.rep f)
  map_id i := Quotient.sound (D.unit i).equivalent
  map_comp f g := Quotient.sound (D.composition f g).equivalent

/-- A context family retains every specified representative and identification/unit/composition tree. -/
structure Closed (U : ∀ i, DeclarationContext (D.presentation i)) : Prop where
  representative : ∀ {i m} (f : i ⟶ m), RepresentativeSupported (D.rep f) (U i) (U m)
  unit : ∀ i, ComparisonSupported (D.unit i) (U i) (U i)
  composition : ∀ {i m n} (f : i ⟶ m) (g : m ⟶ n),
    ComparisonSupported (D.composition f g) (U i) (U n)
  identificationLeft : ∀ a, RepresentativeSupported (D.identificationLeft a)
    (U (D.identificationSource a)) (U (D.identificationTarget a))
  identificationRight : ∀ a, RepresentativeSupported (D.identificationRight a)
    (U (D.identificationSource a)) (U (D.identificationTarget a))
  identification : ∀ a, ComparisonSupported (D.identification a)
    (U (D.identificationSource a)) (U (D.identificationTarget a))

/-- Every declared identification supplies an equivalence in the existing Part I sense. -/
theorem identification_equivalent (a : D.identificationIndex) :
    (D.identificationLeft a).Equivalent (D.identificationRight a) :=
  (D.identification a).equivalent

/-- The admissible context families retain the same original arrow indices. -/
abbrev ClosedContextFamily :=
  {U : ∀ i, DeclarationContext (D.presentation i) // D.Closed U}

end ChosenInterpretations

end SHIGURE.SemanticChanges.SetTheory
