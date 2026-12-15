import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraSection
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeAlgebraPositive

/-!
# The last extra degeneracy on forms (Appendix C.1)

The algebra section at the coefficient end commutes with augmentation.
The induced maps on relative differentials therefore still satisfy the
face identities after extension of scalars to the coefficient algebra.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Algebra.Extension PolynomialResolution Simplicial
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
  (s : A →ₐ[k] stage A 1) (hs : (evaluate A 0).comp s = AlgHom.id k A)

/-- Insertion is a map of extensions over A. -/
def insertHom (n : ℕ) : (presentation A n).Hom (presentation A (n+1)) where
  toRingHom := (insertSection A s (n+1)).toRingHom
  toRingHom_algebraMap x := (insertSection A s (n+1)).commutes x
  algebraMap_toRingHom x := DFunLike.congr_fun (augment_insert A s hs (n+1)) x

/-- The induced extra degeneracy after taking differentials. -/
def insertForms (n : ℕ) : (forms A) _⦋n⦌ ⟶ (forms A) _⦋n+1⦌ :=
  ModuleCat.ofHom (CotangentSpace.map (insertHom A s hs n))

/-- Earlier faces commute with the extra degeneracy on one-forms. -/
theorem face_insertForms (n : ℕ) (i : Fin (n+2)) :
    insertForms A s hs (n+1) ≫ (forms A).δ i.castSucc =
      (forms A).δ i ≫ insertForms A s hs n := by
  have h : (face A i.castSucc).comp (insertHom A s hs (n+1)) =
      (insertHom A s hs n).comp (face A i) := by
    apply Algebra.Extension.Hom.ext
    exact congrArg AlgHom.toRingHom (face_insert A s n i)
  have he := congrArg CotangentSpace.map h
  rw [CotangentSpace.map_comp, CotangentSpace.map_comp] at he
  exact ModuleCat.hom_ext he

/-- The last face is a left inverse on one-forms. -/
theorem last_insertForms (n : ℕ) :
    insertForms A s hs n ≫ (forms A).δ (Fin.last (n+1)) = 𝟙 _ := by
  have h : (face A (Fin.last (n+1))).comp (insertHom A s hs n) = .id _ := by
    apply Algebra.Extension.Hom.ext
    exact congrArg AlgHom.toRingHom (last_insert A s hs n)
  have he := congrArg CotangentSpace.map h
  rw [CotangentSpace.map_comp, CotangentSpace.map_id] at he
  exact ModuleCat.hom_ext he

include hs in
/-- Over a retract of a polynomial algebra, all positive homology vanishes. -/
theorem full_exact_of_section (n : ℕ) : (full A).ExactAt (n+1) := by
  apply normalized_exact_of_last (forms A)
  intro x hx
  refine ⟨insertForms A s hs (n+1) x, ?_,
    ConcreteCategory.congr_hom (last_insertForms A s hs (n+1)) x⟩
  intro i
  refine (ConcreteCategory.congr_hom (face_insertForms A s hs n i) x).trans ?_
  exact (congrArg (insertForms A s hs n).hom (hx i)).trans (map_zero _)

end SHIGURE.Cotangent
