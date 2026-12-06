import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearPrimitiveChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedLinearChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearStateCoefficientTransport

/-! # Whole state maps and fixed data under supported context restriction

Proposition 7.9(4) and Construction 7.5 retain arbitrary linear state maps.
The map below is the existing native declaration reduct followed by SEM-C's
actual interpretation/context square. The original raw linear family is read
back on every retained sort, before or after constructing the native model Hom.

## Implementation notes

The native named-reduct functor is used for its literal carrier readout and is
identified with Part I's selected-model functor by its existing equality. Fixed
primitive data are compared as entire named natural reducts, with the original
rank equalities. Neither a new closure predicate nor a chosen semantic image is
introduced.
-/

universe u j h
noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {R : Type u} [CommRing R]
  {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {I : Interpretation P.theory Q.theory}
  {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}

/-- Evaluation of the natural reduct is also the literal native named-reduct model. -/
theorem NaturalModel.contextRestrict_evaluate_native (hU : U ≤ Ub)
    {m : (Selected.signature Ub).SortType → ℕ}
    (A : NaturalModel R (Selected.theory Ub) m)
    (K : Type u) [CommRing K] [Algebra R K] :
    (A.contextRestrict hU).evaluate K =
      (Copying.restrictNativePresentation hU).obj (A.evaluate K) := by
  rw [Copying.restrictNativePresentation_eq]
  exact A.contextRestrict_evaluate hU K

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- The original supported syntax square in literal native named-reduct form. -/
theorem supportedInterpretation_native_context_square
    (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
    (hU : U ≤ Ub) (hV : V ≤ Vb) :
    large.restrictedInterpretation.pullback ⋙ Copying.restrictNativePresentation hU =
      Copying.restrictNativePresentation hV ⋙ small.restrictedInterpretation.pullback := by
  rw [Copying.restrictNativePresentation_eq, Copying.restrictNativePresentation_eq]
  exact supportedInterpretation_model_context_square small large hU hV

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Restrict an arbitrary actual model arrow through the same supported original representative. -/
def supportedModelHomRestriction
    (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
    (hU : U ≤ Ub) (hV : V ≤ Vb)
    {A : Model (Selected.theory Ub)} {B : Model (Selected.theory Vb)}
    (f : A ⟶ large.restrictedInterpretation.pullback.obj B) :
    (Copying.restrictNativePresentation hU).obj A ⟶
      small.restrictedInterpretation.pullback.obj ((Copying.restrictNativePresentation hV).obj B) :=
  (Copying.restrictNativePresentation hU).map f ≫
    eqToHom (congrArg (fun F => F.obj B)
      (supportedInterpretation_native_context_square small large hU hV))

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Native restriction keeps every original map value at the retained source sort. -/
theorem supportedModelHomRestriction_apply
    (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
    (hU : U ≤ Ub) (hV : V ≤ Vb)
    {A : Model (Selected.theory Ub)} {B : Model (Selected.theory Vb)}
    (f : A ⟶ large.restrictedInterpretation.pullback.obj B)
    (s : Selected.SortName U) (x : A.obj.carrier ((Selected.namesOfLE hU).onSort s)) :
    (supportedModelHomRestriction small large hU hV f).hom.onSort s x =
      f.hom.onSort ((Selected.namesOfLE hU).onSort s) x := by
  simp only [supportedModelHomRestriction, Model.comp_apply, Model.eqToHom_apply]
  rfl

variable (small : RepresentativeSupported I U V) (large : RepresentativeSupported I Ub Vb)
  (hU : U ≤ Ub) (hV : V ≤ Vb)
  {m : (Selected.signature Ub).SortType → ℕ}
  {n : (Selected.signature Vb).SortType → ℕ}

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Retain the same original independent linear map at every retained source sort. -/
def restrictSupportedLinearFamily
    (H : NaturalLinearStateFamily R large.restrictedInterpretation.onSort m n) :
    NaturalLinearStateFamily R small.restrictedInterpretation.onSort
      (m ∘ (Selected.namesOfLE hU).onSort) (n ∘ (Selected.namesOfLE hV).onSort) :=
  fun s => H ((Selected.namesOfLE hU).onSort s)

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- The complete raw linear map is unchanged on each retained carrier over every algebra. -/
@[simp] theorem restrictSupportedLinearFamily_app
    (H : NaturalLinearStateFamily R large.restrictedInterpretation.onSort m n)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (m ((Selected.namesOfLE hU).onSort s)) → K) :
    (restrictSupportedLinearFamily small large hU hV H).app K s x =
      H.app K ((Selected.namesOfLE hU).onSort s) x := rfl

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Generic matrix extraction retains the same entire rectangular matrix, including rank zero. -/
theorem restrictSupportedLinearFamily_matrices
    (H : NaturalLinearStateFamily R large.restrictedInterpretation.onSort m n)
    (s : Selected.SortName U) :
    (restrictSupportedLinearFamily small large hU hV H).matrices s =
      H.matrices ((Selected.namesOfLE hU).onSort s) := rfl

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Arbitrary coefficient transport and supported raw-state restriction commute on the whole linear family. -/
theorem restrictSupportedLinearFamily_baseChange
    (H : NaturalLinearStateFamily R large.restrictedInterpretation.onSort m n)
    {R' : Type u} [CommRing R'] (b : R →+* R') :
    restrictSupportedLinearFamily small large hU hV (H.semanticBaseChange b) =
      (restrictSupportedLinearFamily small large hU hV H).semanticBaseChange b := rfl

variable {A : NaturalModel R (Selected.theory Ub) m}
  {B : NaturalModel R (Selected.theory Vb) n}

/-- The actual native mixed arrow, with whole independently chosen natural endpoints. -/
def NaturalLinearPrimitiveChange.contextModelHom
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B)
    (K : Type u) [CommRing K] [Algebra R K] :
    (A.contextRestrict hU).evaluate K ⟶
      small.restrictedInterpretation.pullback.obj ((B.contextRestrict hV).evaluate K) :=
  eqToHom (A.contextRestrict_evaluate_native hU K) ≫
    supportedModelHomRestriction small large hU hV (H.toModelHom K) ≫
      small.restrictedInterpretation.pullback.map (eqToHom (B.contextRestrict_evaluate_native hV K).symm)

/-- The actual native mixed arrow reads exactly the original independent raw state map. -/
theorem NaturalLinearPrimitiveChange.contextModelHom_apply
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (m ((Selected.namesOfLE hU).onSort s)) → K) :
    (H.contextModelHom small large hU hV K).hom.onSort s x =
      H.val.app K ((Selected.namesOfLE hU).onSort s) x := by
  simp only [NaturalLinearPrimitiveChange.contextModelHom, Model.comp_apply,
    Model.eqToHom_apply, Interpretation.pullback_map_apply,
    supportedModelHomRestriction_apply, NaturalLinearPrimitiveChange.toModelHom_apply]
  rfl

/-- The original primitive equations restrict by the actual native all-Hom construction. -/
def NaturalLinearPrimitiveChange.contextRestrict
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B) :
    NaturalLinearPrimitiveChange small.restrictedInterpretation
      (A.contextRestrict hU) (B.contextRestrict hV) :=
  ⟨restrictSupportedLinearFamily small large hU hV H.val, fun K _ _ => by
    have native := (PrimitiveModelMap.ofModelHom (H.contextModelHom small large hU hV K)).property
    have values : (H.contextModelHom small large hU hV K).hom.onSort =
        (restrictSupportedLinearFamily small large hU hV H.val).app K := by
      funext s x
      exact H.contextModelHom_apply small large hU hV K s x
    change PrimitivePreserves small.restrictedInterpretation
      ((A.contextRestrict hU).evaluate K) ((B.contextRestrict hV).evaluate K)
      (H.contextModelHom small large hU hV K).hom.onSort at native
    rw [values] at native
    exact native⟩

/-- Constructing the model Hom before or after context restriction gives the same whole native arrow. -/
theorem NaturalLinearPrimitiveChange.contextRestrict_toModelHom
    (H : NaturalLinearPrimitiveChange large.restrictedInterpretation A B)
    (K : Type u) [CommRing K] [Algebra R K] :
    (H.contextRestrict small large hU hV).toModelHom K = H.contextModelHom small large hU hV K := by
  apply Model.hom_ext
  intro s x
  exact (H.contextModelHom_apply small large hU hV K s x).symm

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Shared-sort identity is retained at every original shared sort kept by the source context. -/
theorem restrictSupportedLinearFamily_fixesSharedSorts
    (H : NaturalLinearStateFamily R large.restrictedInterpretation.onSort m n)
    (fixed : Set (Selected.SortName Ub))
    (ranks : ∀ s ∈ fixed, n (large.restrictedInterpretation.onSort s) = m s)
    (fixes : fixesSharedSorts fixed ranks H) :
    fixesSharedSorts ((Selected.namesOfLE hU).onSort ⁻¹' fixed)
      (fun s hs => ranks ((Selected.namesOfLE hU).onSort s) hs)
      (restrictSupportedLinearFamily small large hU hV H) := by
  intro K inst alg s hs x j
  exact fixes K ((Selected.namesOfLE hU).onSort s) hs x j

section FixedReduct

variable {F : Signature.{u}} [IsEmpty F.Rel] [IsEmpty F.Partial]
  {fixedRank : F.SortType → ℕ}

/-- Retaining a shared primitive subsignature preserves the entire independently supplied
fixed natural reduct, with exactly its original rank identifications. -/
theorem NaturalModel.contextRestrict_fixedPolynomialReduct
    (A : NaturalModel R (Selected.theory Ub) m)
    (names : SignatureNames F (Selected.signature U))
    (same : ∀ s, m ((Selected.namesOfLE hU).onSort (names.onSort s)) = fixedRank s)
    (D : NaturalStructure R F fixedRank) :
    FixedPolynomialReduct names same (A.contextRestrict hU).val D ↔
      FixedPolynomialReduct ((Selected.namesOfLE hU).comp names) same A.val D := by
  rw [fixedPolynomialReduct_iff_natural, fixedPolynomialReduct_iff_natural]
  change ((A.val.restrict (Selected.namesOfLE hU)).restrict names).changeRank (funext same) = D ↔ _
  rw [NaturalStructure.restrict_comp]

end FixedReduct

/-- The actual supported interpreted model retains every inherited primitive
degree bound after declaration restriction. -/
theorem NaturalModel.interpretationPullback_context_hasDegreeBounds
    (B : NaturalModel R (Selected.theory Vb) n)
    (d : PrimitiveDegreeBounds (Selected.signature Ub))
    (bounded : (B.interpretationPullback large.restrictedInterpretation).val.HasDegreeBounds d) :
    ((B.contextRestrict hV).interpretationPullback small.restrictedInterpretation).val.HasDegreeBounds
      (d.restrict (Selected.namesOfLE hU)) := by
  rw [← B.interpretationPullback_contextRestrict small large hU hV]
  exact bounded.restrict (Selected.namesOfLE hU)

/-- The exact generic test on the original replacement terms is inherited by
the supported restricted representative; it is not a new context certificate. -/
theorem TranslationDegreeAt.contextRestrict
    (B : NaturalModel R (Selected.theory Vb) n)
    (d : PrimitiveDegreeBounds (Selected.signature Ub))
    (bounded : TranslationDegreeAt large.restrictedInterpretation B d) :
    TranslationDegreeAt small.restrictedInterpretation (B.contextRestrict hV)
      (d.restrict (Selected.namesOfLE hU)) := by
  apply (NaturalModel.interpretationPullback_hasDegreeBounds_iff _ _ _).1
  exact B.interpretationPullback_context_hasDegreeBounds small large hU hV d
    ((NaturalModel.interpretationPullback_hasDegreeBounds_iff _ _ _).2 bounded)

/-- The actual SEM-C admissible context family specializes the whole natural
model square, preserving the original theory arrow index and chosen proof trees. -/
theorem NaturalModel.interpretationPullback_closedContext
    {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
    [∀ i, IsEmpty (D.presentation i).signature.Rel]
    [∀ i, IsEmpty (D.presentation i).signature.Partial]
    (C E : D.ClosedContextFamily) (inside : C ≤ E)
    {i t : J} (f : i ⟶ t)
    {rank : (Selected.signature (E.val t)).SortType → ℕ}
    (B : NaturalModel R (Selected.theory (E.val t)) rank) :
    (B.interpretationPullback (E.property.representative f).restrictedInterpretation).contextRestrict
        (inside i) =
      (B.contextRestrict (inside t)).interpretationPullback
        (C.property.representative f).restrictedInterpretation :=
  B.interpretationPullback_contextRestrict (C.property.representative f)
    (E.property.representative f) (inside i) (inside t)

end SHIGURE.PolynomialRealizations
