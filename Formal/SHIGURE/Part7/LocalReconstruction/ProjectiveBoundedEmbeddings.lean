import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelRestrictions
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialRetainedSquares

/-! # Both inclusions for bounded algebra-test presentations

## Implementation notes

The rank of an admissible table is equal to the specified rank.
On read models a chosen presentation is the very same after forgetting
bounds. We compare its concrete isomorphism before looking at arrows.
Thus no compatibility of choices is an extra hypothesis.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges

noncomputable section

variable {R S L : Type u} [CommRing R] [CommRing S] [CommRing L] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}

/-- Forgetting the bounds does not change the assembled sheaf model. -/
theorem boundedAssemble_forget (A : Bounded R T rank d) :
    LocallyFreePolynomialModels.ofBounded (boundedAssemble A) = A.obj.assemble := by
  rcases A with ⟨A, h, _⟩
  subst rank
  rfl

/-- The assembly square commutes strictly on all models and all their linear maps. -/
theorem boundedAssembly_forget (R : Type u) [CommRing R]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedAssembly R T rank d ⋙ LocallyFreePolynomialModels.boundedEmbedding rank d =
      (bounds R T rank d).ι ⋙ assembly R T := by
  refine CategoryTheory.Functor.ext (fun G => boundedAssemble_forget G) ?_
  intro G K H
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  rw [LocallyFreePolynomialModels.comp_onSort, LocallyFreePolynomialModels.comp_onSort,
    LocallyFreePolynomialModels.eqToHom_onSort, LocallyFreePolynomialModels.eqToHom_onSort]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The inverse square commutes after forgetting the labels on both sides. -/
theorem boundedReading_forget (R : Type u) [CommRing R]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedReading R T rank d ⋙ (bounds R T rank d).ι =
      LocallyFreePolynomialModels.boundedEmbedding rank d ⋙ reading R T := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B H
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (fullyFaithful R T).map_injective
  rw [Functor.comp_map, Functor.comp_map, reading_map]
  let i := LocallyFreePolynomialModels.boundedEmbedding (X := Spec (.of R)) (T := T) rank d
  have e := congrArg i.map (boundedReading_map R T rank d H)
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [← boundedRecover_forget A, ← boundedRecover_forget B]
  exact e

/-- Paste the three forgetful squares for assembly, change and reading.
No inverse identities between presentations are needed in this step. -/
theorem forget_transfer {L L' M M' C C' D D' : Type*}
    [Category L] [Category L'] [Category M] [Category M']
    [Category C] [Category C'] [Category D] [Category D']
    {a : L ⥤ C} {b : L' ⥤ C'} {F : C ⥤ D} {G : C' ⥤ D'} {r : D ⥤ M} {s : D' ⥤ M'}
    {i : L ⥤ L'} {j : C ⥤ C'} {k : D ⥤ D'} {l : M ⥤ M'}
    (e : a ⋙ j = i ⋙ b) (u : F ⋙ k = j ⋙ G) (v : r ⋙ l = k ⋙ s) :
    (a ⋙ F ⋙ r) ⋙ l = i ⋙ b ⋙ G ⋙ s := by
  rw [Functor.assoc, Functor.assoc, v, ← Functor.assoc F, u, Functor.assoc j G,
    ← Functor.assoc, e, Functor.assoc]

/-- The transferred bounded pullback has precisely the original comparisons
on projective presentations after forgetting the numerical constraints. -/
theorem boundedPullback_forget (f : Spec (.of S) ⟶ Spec (.of R))
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedPullback f T rank d ⋙ (bounds S T rank d).ι =
      (bounds R T rank d).ι ⋙ pullback T f :=
  forget_transfer (boundedAssembly_forget R rank d) (boundedEmbedding_pullback rank d f)
    (boundedReading_forget S rank d)

/-- The semantic construction is exactly the lift arising from the
independent rank and degree checks on the transported local table. -/
theorem boundedPullback_eq_lift (f : Spec (.of S) ⟶ Spec (.of R))
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedPullback f T rank d = (bounds S T rank d).lift ((bounds R T rank d).ι ⋙ pullback T f)
      (fun A => pullback_bounds f A.obj A.property) :=
  SheafPolynomial.forget_injective (boundedPullback_forget f rank d)

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
