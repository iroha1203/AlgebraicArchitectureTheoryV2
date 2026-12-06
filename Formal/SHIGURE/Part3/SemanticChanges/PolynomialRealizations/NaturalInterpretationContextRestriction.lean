import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.RestrictionCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.OrderedSetContextModels

/-! # Supported declaration restriction of natural polynomial models

Proposition 7.9(4) uses the original representative and its original proof-tree
supports from Setting 7.1. The existing SEM-C syntax and native model square
lift to the independent natural operations, without adding a context predicate.

## Implementation notes

The underlying natural reduct is the existing typed-name restriction. Source
Laws come from the native selected-model functor. Equality is checked on the
whole actual model on every coefficient algebra, so neither a polynomial image
nor a preservation certificate defines the semantic objects.
-/

universe u
noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory DeclarationContext SemanticChanges.SetTheory

variable {R R' : Type u} [CommRing R] [CommRing R']
  {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- The selected-signature API likewise has no relation names when the original has none. -/
instance selectedSignatureRelIsEmpty (U : DeclarationContext P) :
    IsEmpty (Selected.signature U).Rel :=
  ⟨fun r => isEmptyElim r.val⟩

/-- The selected-signature API retains only original partial-operation names. -/
instance selectedSignaturePartialIsEmpty (U : DeclarationContext P) :
    IsEmpty (Selected.signature U).Partial :=
  ⟨fun p => isEmptyElim p.val⟩

/-- A selected relation name is an original relation name; no new emptiness premise is needed. -/
instance selectedTheoryRelIsEmpty (U : DeclarationContext P) :
    IsEmpty (Selected.theory U).signature.Rel :=
  ⟨fun r => isEmptyElim r.val⟩

/-- Selecting declarations cannot introduce a partial-operation name absent from the original signature. -/
instance selectedTheoryPartialIsEmpty (U : DeclarationContext P) :
    IsEmpty (Selected.theory U).signature.Partial :=
  ⟨fun p => isEmptyElim p.val⟩

/-- Restrict a natural model by the original selected names and the existing native Law reduct. -/
def NaturalModel.contextRestrict {U V : DeclarationContext P} (inside : U ≤ V)
    {rank : (Selected.signature V).SortType → ℕ}
    (A : NaturalModel R (Selected.theory V) rank) :
    NaturalModel R (Selected.theory U) (rank ∘ (Selected.namesOfLE inside).onSort) :=
  ⟨A.val.restrict (Selected.namesOfLE inside), fun K _ _ => by
    rw [NaturalStructure.toStructure_restrict]
    exact ((Copying.restrictNativePresentation inside).obj (A.evaluate K)).property⟩

/-- The entire evaluated model is the original Part I selected-model restriction. -/
theorem NaturalModel.contextRestrict_evaluate {U V : DeclarationContext P} (inside : U ≤ V)
    {rank : (Selected.signature V).SortType → ℕ}
    (A : NaturalModel R (Selected.theory V) rank)
    (K : Type u) [CommRing K] [Algebra R K] :
    (A.contextRestrict inside).evaluate K = (Selected.modelRestriction inside).obj (A.evaluate K) := by
  rw [← Copying.restrictNativePresentation_eq]
  apply ObjectProperty.FullSubcategory.ext
  exact A.val.toStructure_restrict (Selected.namesOfLE inside) K

/-- Arbitrary coefficient change commutes with the whole natural context reduct. -/
theorem NaturalModel.contextRestrict_baseChange {U V : DeclarationContext P} (inside : U ≤ V)
    {rank : (Selected.signature V).SortType → ℕ}
    (A : NaturalModel R (Selected.theory V) rank) (b : R →+* R') :
    (A.contextRestrict inside).baseChange b = (A.baseChange b).contextRestrict inside := by
  apply Subtype.ext
  exact A.val.restrict_baseChange (Selected.namesOfLE inside) b

variable {I : Interpretation P.theory Q.theory}
  {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- The supported original representative supplies the native whole-model square.
Only original supports and componentwise context inclusions are inputs. -/
theorem supportedInterpretation_model_context_square
    (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
    (hU : U ≤ Ub) (hV : V ≤ Vb) :
    large.restrictedInterpretation.pullback ⋙ Selected.modelRestriction hU =
      Selected.modelRestriction hV ⋙ small.restrictedInterpretation.pullback :=
  model_context_square hU hV large.restrictedInterpretation small.restrictedInterpretation
    (small.nested_sort_square large hU hV) (small.nested_formula_square large hU hV)

/-- Restricting a pulled natural model equals pulling the restricted model along
the supported original representative, on every operation and every original Law. -/
theorem NaturalModel.interpretationPullback_contextRestrict
    (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
    (hU : U ≤ Ub) (hV : V ≤ Vb)
    {rank : (Selected.signature Vb).SortType → ℕ}
    (B : NaturalModel R (Selected.theory Vb) rank) :
    (B.interpretationPullback large.restrictedInterpretation).contextRestrict hU =
      (B.contextRestrict hV).interpretationPullback small.restrictedInterpretation := by
  apply Subtype.ext
  apply (NaturalStructure.eq_iff_toStructure_eq _ _).mpr
  intro K inst alg
  have native := congrArg (fun F => (F.obj (B.evaluate K)).obj)
    (supportedInterpretation_model_context_square small large hU hV)
  change (((B.interpretationPullback large.restrictedInterpretation).contextRestrict hU).evaluate K).obj =
    (((B.contextRestrict hV).interpretationPullback small.restrictedInterpretation).evaluate K).obj
  rw [NaturalModel.contextRestrict_evaluate, NaturalModel.interpretationPullback_evaluate,
    NaturalModel.interpretationPullback_evaluate, NaturalModel.contextRestrict_evaluate]
  exact native

/-- The same whole-model square holds after every coefficient homomorphism,
including nonflat maps. Its representative and original proof trees stay fixed. -/
theorem NaturalModel.interpretationPullback_contextRestrict_after_baseChange
    (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
    (hU : U ≤ Ub) (hV : V ≤ Vb)
    {rank : (Selected.signature Vb).SortType → ℕ}
    (B : NaturalModel R (Selected.theory Vb) rank) (b : R →+* R') :
    ((B.baseChange b).interpretationPullback large.restrictedInterpretation).contextRestrict hU =
      ((B.baseChange b).contextRestrict hV).interpretationPullback small.restrictedInterpretation :=
  (B.baseChange b).interpretationPullback_contextRestrict small large hU hV

end SHIGURE.PolynomialRealizations
