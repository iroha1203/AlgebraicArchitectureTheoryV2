import Formal.SHIGURE.Part7.LocalReconstruction.SheafDegreeRestrictions
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialSquares
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeDescent

/-! # Forgetting numerical bounds in both directions of Theorem 22.2a(3)

## Implementation notes

For a bounded table the rank label agrees propositionally with the
specified rank. We identify the two routes to the variable-rank models
on objects first, then track the endpoint transports on each sort.
The semantic embedding reflects functor equalities: structures determine
the bounded objects and the original maps still determine all arrows.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges DeclarationContext

noncomputable section

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}

/-- With the rank equality of a bounded table, forgetting its degree after
assembly restores the actual assembly of the underlying table. -/
theorem boundedAssemble_forget (G : Bounded X T rank d) :
    LocallyFreePolynomialModels.ofBounded (boundedAssemble G) = G.obj.assemble := by
  rcases G with ⟨G, h, _⟩
  subst rank
  rfl

/-- Forgetting the degree condition commutes with assembly on the entire category. -/
theorem boundedAssembly_forget (X : Scheme.{u})
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedAssembly X T rank d ⋙ LocallyFreePolynomialModels.boundedEmbedding rank d =
      (tableCondition X T rank d).ι ⋙ assembly X T := by
  refine CategoryTheory.Functor.ext (fun G => boundedAssemble_forget G) ?_
  intro G K H
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  rw [LocallyFreePolynomialModels.comp_onSort, LocallyFreePolynomialModels.comp_onSort,
    LocallyFreePolynomialModels.eqToHom_onSort, LocallyFreePolynomialModels.eqToHom_onSort]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A square between strict equivalences also commutes for their inverses. -/
theorem inverse_square {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (a : A ⥤ B) (b : C ⥤ D) (r : B ⥤ A) (s : D ⥤ C) (i : A ⥤ C) (j : B ⥤ D)
    (ra : r ⋙ a = 𝟭 _) (bs : b ⋙ s = 𝟭 _) (e : a ⋙ j = i ⋙ b) : r ⋙ i = j ⋙ s := by
  have h := congrArg (fun F => r ⋙ F ⋙ s) e
  change (r ⋙ a) ⋙ j ⋙ s = r ⋙ i ⋙ (b ⋙ s) at h
  rw [ra, bs, Functor.id_comp, Functor.comp_id] at h
  exact h.symm

/-- Reading a fixed-rank model and retaining all its original arrows commutes
with the two inclusions. -/
theorem boundedReading_forget (X : Scheme.{u})
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    boundedReading X T rank d ⋙ (tableCondition X T rank d).ι =
      LocallyFreePolynomialModels.boundedEmbedding rank d ⋙ reading X T :=
  inverse_square _ _ _ _ _ _ (boundedReading_assembly X T rank d)
    (assembly_reading X T) (boundedAssembly_forget X rank d)

/-- Postcomposition with a functor injective on objects and on each Hom reflects
strict equality, including the induced transports of the two endpoints. -/
theorem cancel_embedding {A B C : Type*} [Category A] [Category B] [Category C]
    (i : B ⥤ C) (hi : Function.Injective i.obj)
    (hm : ∀ b b', Function.Injective (i.map (X := b) (Y := b')))
    {F G : A ⥤ B} (e : F ⋙ i = G ⋙ i) : F = G := by
  refine CategoryTheory.Functor.ext (fun a => hi (CategoryTheory.Functor.congr_obj e a)) ?_
  intro x y f
  apply hm
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom e f

/-- The semantic bounded embedding detects functor equalities because the structure
determines the bounded model and no linear comparison has been identified. -/
theorem boundedEmbedding_cancel {A : Type*} [Category A]
    {F G : A ⥤ SheafPolynomialModel X T rank d}
    (e : F ⋙ LocallyFreePolynomialModels.boundedEmbedding rank d =
      G ⋙ LocallyFreePolynomialModels.boundedEmbedding rank d) : F = G :=
  cancel_embedding (LocallyFreePolynomialModels.boundedEmbedding rank d)
    (fun _ _ h => SheafPolynomialModel.ext
      (congrArg (fun M : LocallyFreePolynomialModels X T => M.str) h))
    (fun M N => (LocallyFreePolynomialModels.boundedHomEquiv M N).injective) e

variable (rank d)

/-- Forgetting the specified bounds retains the pullback on every table and arrow. -/
theorem boundedPullback_forget (f : Y ⟶ X) :
    boundedPullback T rank d f ⋙ (tableCondition Y T rank d).ι =
      (tableCondition X T rank d).ι ⋙ pullback T f := rfl

/-- Assembly at the prescribed ranks and degrees commutes with the original
coefficient change of Part 3 on the entire category. -/
theorem boundedPullback_assembly (f : Y ⟶ X) :
    boundedPullback T rank d f ⋙ boundedAssembly Y T rank d =
      boundedAssembly X T rank d ⋙ sheafPolynomialModelPullback f := by
  apply boundedEmbedding_cancel
  rw [Functor.assoc, boundedAssembly_forget, ← Functor.assoc, boundedPullback_forget,
    Functor.assoc, pullback_assembly, Functor.assoc (boundedAssembly X T rank d),
    boundedEmbedding_pullback, ← Functor.assoc (boundedAssembly X T rank d),
    boundedAssembly_forget, Functor.assoc]

/-- The inverse square holds with the very same ranks and degrees over the new base. -/
theorem boundedReading_pullback (f : Y ⟶ X) :
    boundedReading X T rank d ⋙ boundedPullback T rank d f =
      sheafPolynomialModelPullback f ⋙ boundedReading Y T rank d :=
  inverse_square _ _ _ _ _ _ (boundedReading_assembly X T rank d)
    (boundedAssembly_reading Y T rank d) (boundedPullback_assembly rank d f).symm

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
