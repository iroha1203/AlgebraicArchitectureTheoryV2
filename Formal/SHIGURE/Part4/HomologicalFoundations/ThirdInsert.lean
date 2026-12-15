import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdStage

/-!
# The last extra degeneracy over the coefficient algebra (C.1)

## Implementation notes

At a polynomial vertex the variables give an algebra section of evaluation.
Iterating the free algebra functor on this section gives maps over A, so
the face identities pass to absolute forms with coefficients in A.
The extra degeneracy on underlying sets need not preserve addition.
-/

noncomputable section
namespace SHIGURE.Transitivity.Third
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}
  (T : Tower A) (s : T.Q →ₐ[k] stage T.Q 1)
  (hs : (evaluate T.Q 0).comp s = AlgHom.id k T.Q)

/-- Insert the section at the innermost layer. The splitting ensures that
the composite augmentation through the upper algebra is unchanged. -/
def insert (n : ℕ) : layer T (n+1) ⟶ layer T (n+2) :=
  diag (Cotangent.insertSection T.Q s (n+1)) fun x =>
    congrArg T.aug (DFunLike.congr_fun (Cotangent.augment_insert T.Q s hs (n+1)) x)

/-- Earlier faces pass through insertion, so it preserves their common
kernel after taking absolute forms in the additional resolution. -/
theorem insert_face (n : ℕ) (i : Fin (n+2)) :
    insert T s hs (n+1) ≫ actLayer T (SimplexCategory.δ i.castSucc).toOrderHom =
      actLayer T (SimplexCategory.δ i).toOrderHom ≫ insert T s hs n := by
  apply Tower.Hom.ext <;> exact Cotangent.face_insert T.Q s n i

/-- In degree zero the first face of the insertion factors through the
augmentation, giving the degree-zero contraction identity. -/
theorem insert_first :
    insert T s hs 0 ≫ actLayer T (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
      edge T ≫ sectionEdge T s hs := by
  have h : (pull T.Q (SimplexCategory.δ (0 : Fin 2)).toOrderHom).comp
      (Cotangent.insertSection T.Q s 1) = s.comp (pull T.Q (empty 1)) := by
    rw [first_face, augmentation_eval]
    exact Cotangent.evaluate_insert T.Q s 0
  apply Tower.Hom.ext <;> exact h

/-- The splitting of evaluation makes insertion a section of the last
face at every degree of the additional resolution. -/
theorem insert_last (n : ℕ) :
    insert T s hs n ≫ actLayer T (SimplexCategory.δ (Fin.last (n+1))).toOrderHom =
      𝟙 (layer T (n+1)) := by
  apply Tower.Hom.ext <;> exact Cotangent.last_insert T.Q s hs n

end SHIGURE.Transitivity.Third
