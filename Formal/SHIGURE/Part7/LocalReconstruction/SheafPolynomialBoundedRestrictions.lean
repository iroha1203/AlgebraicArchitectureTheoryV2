import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialBoundedEmbeddings

/-! # Declaration restriction on fixed-rank sheaf models

## Implementation notes

Apply the original Part 3 interpretation to the model and its arrows.
The bound for each retained symbol follows from reindexing its inputs.
The two embeddings then detect the restriction squares, with equality
of functors at the prescribed ranks and degrees.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
  SemanticChanges DeclarationContext Selection

noncomputable section

variable {X Y : Scheme.{u}} {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {U V W : DeclarationContext P}

/-- Assembly commutes with the original interpretation of a supported inclusion. -/
theorem restriction_assembly (X : Scheme.{u}) (h : U ≤ V) :
    restriction X h ⋙ assembly X (Selected.theory U) =
      assembly X (Selected.theory V) ⋙ SheafContextFamilies.contextRestrictionFunctor h :=
  interpret_assembly X (SetTheory.contextInterpretation h)

/-- Reading retains the supported Part 3 reduct, including every comparison. -/
theorem reading_restriction (X : Scheme.{u}) (h : U ≤ V) :
    reading X (Selected.theory V) ⋙ restriction X h =
      SheafContextFamilies.contextRestrictionFunctor h ⋙ reading X (Selected.theory U) :=
  reading_interpret X (SetTheory.contextInterpretation h)

/-- Impose the inherited degree labels on the actual semantic reduct. -/
def restrictedModel (h : U ≤ V) {rank : Selected.SortName V → ℕ}
    {d : SheafPolynomialDegreeBounds (Selected.signature V)}
    (A : SheafPolynomialModel X (Selected.theory V) rank d) :
    SheafPolynomialModel X (Selected.theory U)
      (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) :=
  ((SheafContextFamilies.contextRestrictionFunctor h).obj
    (LocallyFreePolynomialModels.ofBounded A)).toBounded (degrees h d)
      (context_degrees h _ A.bounded)

/-- Restrict all Part 3 models of the specified ranks and degrees on the given scheme. -/
def boundedNativeRestriction (X : Scheme.{u}) (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    SheafPolynomialModel X (Selected.theory V) rank d ⥤
      SheafPolynomialModel X (Selected.theory U)
        (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) where
  obj := restrictedModel h
  map {A B} H :=
    (LocallyFreePolynomialModels.boundedHomEquiv (restrictedModel h A)
      (restrictedModel h B)).symm
      ((SheafContextFamilies.contextRestrictionFunctor h).map
        (LocallyFreePolynomialModels.boundedHomEquiv A B H))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- After forgetting the labels this is exactly Part 3 declaration restriction. -/
theorem boundedNativeRestriction_forget (X : Scheme.{u}) (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedNativeRestriction X h rank d ⋙
        LocallyFreePolynomialModels.boundedEmbedding (T := Selected.theory U)
          (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) =
      LocallyFreePolynomialModels.boundedEmbedding (T := Selected.theory V) rank d ⋙
        SheafContextFamilies.contextRestrictionFunctor h := rfl

/-- Forgetting the degree labels commutes with restriction on the tables as well. -/
theorem boundedRestriction_forget (X : Scheme.{u}) (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedRestriction X h rank d ⋙
        (tableCondition X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort)
          (degrees h d)).ι =
      (tableCondition X (Selected.theory V) rank d).ι ⋙ restriction X h := rfl

/-- Assembly commutes with the entire bounded declaration reduct. -/
theorem boundedRestriction_assembly (X : Scheme.{u}) (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedRestriction X h rank d ⋙
        boundedAssembly X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) =
      boundedAssembly X (Selected.theory V) rank d ⋙ boundedNativeRestriction X h rank d := by
  apply boundedEmbedding_cancel
  rw [Functor.assoc, boundedAssembly_forget, ← Functor.assoc, boundedRestriction_forget,
    Functor.assoc, restriction_assembly, Functor.assoc (boundedAssembly X _ _ _),
    boundedNativeRestriction_forget, ← Functor.assoc (boundedAssembly X _ _ _),
    boundedAssembly_forget, Functor.assoc]

/-- Reading commutes with the entire bounded declaration reduct. -/
theorem boundedReading_restriction (X : Scheme.{u}) (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V)) :
    boundedReading X (Selected.theory V) rank d ⋙ boundedRestriction X h rank d =
      boundedNativeRestriction X h rank d ⋙
        boundedReading X (Selected.theory U) (rank ∘ (Selected.namesOfLE h).onSort) (degrees h d) :=
  inverse_square _ _ _ _ _ _ (boundedReading_assembly X _ _ _)
    (boundedAssembly_reading X _ _ _) (boundedRestriction_assembly X h rank d).symm

/-- The full named context retains the identity on every fixed-rank model. -/
theorem boundedNativeRestriction_id (X : Scheme.{u}) (U : DeclarationContext P)
    (rank : Selected.SortName U → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature U)) :
    boundedNativeRestriction X (le_refl U) rank d = 𝟭 _ := by
  apply boundedEmbedding_cancel
  have e : SheafContextFamilies.contextRestrictionFunctor (X := X) (le_refl U) = 𝟭 _ :=
    congrArg (fun a => a.toFunctor) ((SheafContextFamilies.contextModels P X).map_id (op U))
  rw [boundedNativeRestriction_forget, e, Functor.comp_id, Functor.id_comp]
  rfl

/-- Two degree restrictions keep exactly the same models and maps as the composite. -/
theorem boundedNativeRestriction_comp (X : Scheme.{u}) (h : U ≤ V) (k : V ≤ W)
    (rank : Selected.SortName W → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature W)) :
    boundedNativeRestriction X k rank d ⋙
        boundedNativeRestriction X h (rank ∘ (Selected.namesOfLE k).onSort) (degrees k d) =
      boundedNativeRestriction X (h.trans k) rank d := by
  apply boundedEmbedding_cancel
  have e : SheafContextFamilies.contextRestrictionFunctor (X := X) k ⋙
      SheafContextFamilies.contextRestrictionFunctor h =
        SheafContextFamilies.contextRestrictionFunctor (h.trans k) :=
    congrArg (fun a => a.toFunctor) ((SheafContextFamilies.contextModels P X).map_comp
      (homOfLE k).op (homOfLE h).op).symm
  rw [Functor.assoc, boundedNativeRestriction_forget, ← Functor.assoc,
    boundedNativeRestriction_forget, Functor.assoc, e]
  exact (boundedNativeRestriction_forget X (h.trans k) rank d).symm

/-- Restriction and change of base commute directly on bounded Part 3 models. -/
theorem boundedNativeRestriction_pullback (h : U ≤ V)
    (rank : Selected.SortName V → ℕ) (d : SheafPolynomialDegreeBounds (Selected.signature V))
    (f : Y ⟶ X) :
    boundedNativeRestriction X h rank d ⋙ sheafPolynomialModelPullback f =
      sheafPolynomialModelPullback f ⋙ boundedNativeRestriction Y h rank d := by
  apply boundedEmbedding_cancel
  rw [Functor.assoc, boundedEmbedding_pullback, ← Functor.assoc,
    boundedNativeRestriction_forget, Functor.assoc,
    SheafContextFamilies.contextRestriction_scheme_square,
    Functor.assoc (sheafPolynomialModelPullback f), boundedNativeRestriction_forget,
    ← Functor.assoc (sheafPolynomialModelPullback f), boundedEmbedding_pullback,
    Functor.assoc]

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
