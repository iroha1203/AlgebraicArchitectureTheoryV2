import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialPullbacks
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialBounds
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily

/-! # Supported declarations and coefficient changes on polynomial sheaf tables

## Implementation notes

Transport the actual Part 3 interpretation functor through the two strict
round trips. This supplies the specified declaration restriction functor,
the test interpretation on every name, and its square with arbitrary
scheme changes. The precise translated-term degree test controls the
restriction of bounded models. We keep the actual interpretation as an
argument throughout, including the square for supported representatives.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SemanticChanges
  DeclarationContext

noncomputable section

variable {X Y Z : Scheme.{u}} {S T V : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]

/-- Conjugate an original change of scheme or theory by the two reconstruction functors. -/
def transfer (F : LocallyFreePolynomialModels X S ⥤ LocallyFreePolynomialModels Y T) :
    ModelTable X S ⥤ ModelTable Y T :=
  assembly X S ⋙ F ⋙ reading Y T

/-- The transferred identity is exactly the identity on tables. -/
theorem transfer_id (X : Scheme.{u}) (S : Theory.{u})
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] :
    transfer (𝟭 (LocallyFreePolynomialModels X S)) = 𝟭 (ModelTable X S) := by
  rw [transfer, Functor.id_comp, assembly_reading]

/-- Successive transfers cancel the intermediate reading and assembly. -/
theorem transfer_comp (F : LocallyFreePolynomialModels X S ⥤ LocallyFreePolynomialModels Y T)
    (G : LocallyFreePolynomialModels Y T ⥤ LocallyFreePolynomialModels Z V) :
    transfer (F ⋙ G) = transfer F ⋙ transfer G := by
  rw [transfer, transfer, transfer, Functor.assoc F G, Functor.assoc, Functor.assoc,
    ← Functor.assoc (reading Y T) (assembly Y T), reading_assembly, Functor.id_comp]

/-- The local theory change for each specified interpretation. -/
def interpret (X : Scheme.{u}) (i : Interpretation S T) : ModelTable X T ⥤ ModelTable X S :=
  transfer (LocallyFreePolynomialModels.interpretationPullbackFunctor i)

/-- The local reading of a changed model is the original change of all local observations. -/
theorem reading_interpret (X : Scheme.{u}) (i : Interpretation S T) :
    reading X T ⋙ interpret X i =
      LocallyFreePolynomialModels.interpretationPullbackFunctor i ⋙ reading X S := by
  rw [interpret, transfer, ← Functor.assoc, reading_assembly, Functor.id_comp]

/-- Assembly commutes with the full Part 3 interpretation, including all arrows. -/
theorem interpret_assembly (X : Scheme.{u}) (i : Interpretation S T) :
    interpret X i ⋙ assembly X S =
      assembly X T ⋙ LocallyFreePolynomialModels.interpretationPullbackFunctor i := by
  rw [interpret, transfer, Functor.assoc, Functor.assoc, reading_assembly, Functor.comp_id]

/-- Interpretation identity keeps all original tables. -/
theorem interpret_id (X : Scheme.{u}) :
    interpret X (Interpretation.identity T) = 𝟭 (ModelTable X T) := by
  rw [interpret, LocallyFreePolynomialModels.interpretationPullbackFunctor_identity, transfer_id]

/-- Composition keeps the correct contravariant order of the interpretation functors. -/
theorem interpret_comp (X : Scheme.{u}) (v : Interpretation T V) (i : Interpretation S T) :
    interpret X (v.comp i) = interpret X v ⋙ interpret X i := by
  rw [interpret, LocallyFreePolynomialModels.interpretationPullbackFunctor_comp, transfer_comp]
  rfl

/-- Each comparison graph is retained at the actual translated sort. -/
theorem interpret_onSort (i : Interpretation S T) {A B : ModelTable X T}
    (H : A ⟶ B) (s : S.signature.SortType) :
    onSort ((interpret X i).map H) s = onSort H (i.onSort s) :=
  reading_onSort ((LocallyFreePolynomialModels.interpretationPullbackFunctor i).map
    (Hom.assemble H)) s

/-- The entire Part 1 test model is the actual interpretation pullback. -/
theorem interpret_test (i : Interpretation S T) (A : ModelTable X T) (W : Scheme.{u}) (g : W ⟶ X) :
    ((interpret X i).obj A).evaluate W g = i.pullback.obj (A.evaluate W g) := by
  apply Eq.trans _ (A.assemble.interpretationPullback_toModel i W g)
  apply ObjectProperty.FullSubcategory.ext
  exact Primitives.evaluate_read (A.assemble.interpretationPullback i).str W g

/-- The exact carrier and translated-term conditions for landing in a bounded fiber. -/
theorem interpret_condition (i : Interpretation S T) (A : ModelTable X T)
    (rank : S.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds S.signature) :
    tableCondition X S rank d ((interpret X i).obj A) ↔
      A.rank ∘ i.onSort = rank ∧ SheafTranslationDegreeAt i A.assemble d := by
  change A.rank ∘ i.onSort = rank ∧
    (Primitives.read (A.assemble.interpretationPullback i).str).Bounded d ↔ _
  rw [Primitives.bounded_read_iff, LocallyFreePolynomialModels.interpretationPullback_hasDegreeBounds_iff]

/-- Arbitrary coefficient change and the complete interpretation pullback commute. -/
theorem interpret_pullback (f : Y ⟶ X) (i : Interpretation S T) :
    interpret X i ⋙ pullback S f = pullback T f ⋙ interpret Y i := by
  exact (transfer_comp (LocallyFreePolynomialModels.interpretationPullbackFunctor i)
    (LocallyFreePolynomialModels.pullbackFunctor f)).symm.trans
      ((congrArg transfer (LocallyFreePolynomialModels.interpretation_coefficient_square f i)).trans
        (transfer_comp _ _))

section Declarations

variable {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {U V W : DeclarationContext P}

/-- Selected declaration names act by their actual typed interpretation. -/
def restriction (X : Scheme.{u}) (h : U ≤ V) :
    ModelTable X (Selected.theory V) ⥤ ModelTable X (Selected.theory U) :=
  interpret X (SetTheory.contextInterpretation h)

/-- The full selected declaration restriction on Part 1 test models. -/
theorem restriction_test (h : U ≤ V) (A : ModelTable X (Selected.theory V))
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    ((restriction X h).obj A).evaluate Y g =
      (Selected.modelRestriction h).obj (A.evaluate Y g) := by
  apply Eq.trans _ (SheafContextFamilies.contextRestriction_native h A.assemble Y g)
  apply ObjectProperty.FullSubcategory.ext
  exact Primitives.evaluate_read
    ((SheafContextFamilies.contextRestrictionFunctor h).obj A.assemble).str Y g

/-- The retained component is the entire original section map at the specified sort. -/
theorem restriction_onSort (h : U ≤ V) {A B : ModelTable X (Selected.theory V)}
    (H : A ⟶ B) (s : Selected.SortName U) :
    onSort ((restriction X h).map H) s = onSort H ((Selected.namesOfLE h).onSort s) :=
  interpret_onSort (SetTheory.contextInterpretation h) H s

/-- The full declaration set acts as identity on all local records. -/
theorem restriction_id (X : Scheme.{u}) (U : DeclarationContext P) :
    restriction X (le_refl U) = 𝟭 (ModelTable X (Selected.theory U)) := by
  have e : SheafContextFamilies.contextRestrictionFunctor (X := X) (le_refl U) = 𝟭 _ :=
    congrArg (fun a => a.toFunctor) ((SheafContextFamilies.contextModels P X).map_id (op U))
  exact (congrArg transfer e).trans (transfer_id _ _)

/-- Successive support restrictions agree with the single smaller context. -/
theorem restriction_comp (X : Scheme.{u}) (h : U ≤ V) (k : V ≤ W) :
    restriction X k ⋙ restriction X h = restriction X (h.trans k) := by
  have e : SheafContextFamilies.contextRestrictionFunctor (X := X) k ⋙
      SheafContextFamilies.contextRestrictionFunctor h =
        SheafContextFamilies.contextRestrictionFunctor (h.trans k) :=
    congrArg (fun a => a.toFunctor) ((SheafContextFamilies.contextModels P X).map_comp
      (homOfLE k).op (homOfLE h).op).symm
  exact (transfer_comp _ _).symm.trans (congrArg transfer e)

/-- Theorem 22.2a(3). Named restriction commutes with arbitrary scheme coefficient change. -/
theorem restriction_pullback (h : U ≤ V) (f : Y ⟶ X) :
    restriction X h ⋙ pullback (Selected.theory U) f =
      pullback (Selected.theory V) f ⋙ restriction Y h :=
  interpret_pullback f (SetTheory.contextInterpretation h)

/-- Supported interpretation representatives retain the original commutative square
between any larger and smaller declarations. -/
theorem supported_square (X : Scheme.{u}) {I : Interpretation P.theory Q.theory}
    {U' V' : DeclarationContext Q}
    (small : SetTheory.RepresentativeSupported I U U')
    (large : SetTheory.RepresentativeSupported I V V') (h : U ≤ V) (k : U' ≤ V') :
    interpret X large.restrictedInterpretation ⋙ restriction X h =
      restriction X k ⋙ interpret X small.restrictedInterpretation := by
  exact (transfer_comp _ _).symm.trans
    ((congrArg transfer (SheafContextFamilies.supported_context_square
      (X := X) small large h k)).trans (transfer_comp _ _))

end Declarations

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
