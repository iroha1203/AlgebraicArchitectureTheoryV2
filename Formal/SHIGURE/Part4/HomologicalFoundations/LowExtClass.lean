import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentDerived
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Representatives of Ext from the full cotangent complex (Lemma C.1)

The cochain with values in M[0] has a single possible component.
Transport it to normalized forms, keeping track of the incoming and
outgoing differentials on the integer-graded source.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A)

/-- The component on forms, expressed in the cohomological grading. -/
def componentEquiv (n : ℕ) :
    ((full A).X n →ₗ[A] M) ≃+ ((cochain A).X (-(n : ℤ)) ⟶ M) where
  toFun f := (cochainXIso A n).hom ≫ ModuleCat.ofHom f
  invFun g := ((cochainXIso A n).inv ≫ g).hom
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by rw [← Preadditive.comp_add]; rfl

/-- Compatibility with precomposition by the differential. -/
theorem componentEquiv_d (m n : ℕ) (f : (full A).X n →ₗ[A] M) :
    (cochain A).d (-(m : ℤ)) (-(n : ℤ)) ≫ componentEquiv A M n f =
      componentEquiv A M m (f.comp ((full A).d m n).hom) := by
  rw [cochain_d]
  change _ ≫ ((cochainXIso A n).hom ≫ ModuleCat.ofHom f) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Annihilating the image from degree n+1 is the entire cocycle condition. -/
theorem componentEquiv_closed (n : ℕ) (f : (full A).X n →ₗ[A] M) :
    (cochain A).d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) ≫ componentEquiv A M n f = 0 ↔
      f.comp ((full A).d (n+1) n).hom = 0 := by
  rw [componentEquiv_d, map_eq_zero_iff _ (componentEquiv A M _).injective]

/-- The actual Ext class of a map on normalized forms. -/
def extClass (n : ℕ) (f : (full A).X n →ₗ[A] M)
    (hf : f.comp ((full A).d (n+1) n).hom = 0) : extGroup A M (n : ℤ) :=
  (HomComplex.homologyAddEquiv _ _ _).symm (CohomologyClass.mk
    (Cocycle.toSingleMk (componentEquiv A M n f) (neg_add_cancel (n : ℤ))
      (-((n+1 : ℕ) : ℤ)) (by omega) ((componentEquiv_closed A M n f).mpr hf)))

/-- Addition of representatives induces addition on Ext. -/
theorem extClass_add (n : ℕ) (f g : (full A).X n →ₗ[A] M)
    (hf : f.comp ((full A).d (n+1) n).hom = 0)
    (hg : g.comp ((full A).d (n+1) n).hom = 0) :
    extClass A M n (f + g) (by rw [LinearMap.add_comp, hf, hg, add_zero]) =
      extClass A M n f hf + extClass A M n g hg := by
  have e := Cocycle.toSingleMk_add _ _ (neg_add_cancel (n : ℤ)) _ (by omega)
    ((componentEquiv_closed A M n f).mpr hf) ((componentEquiv_closed A M n g).mpr hg)
  simp only [← map_add (componentEquiv A M n)] at e
  unfold extClass
  rw [e, CohomologyClass.mk_add, map_add]

/-- Every cohomology class in nonnegative degree has a representative on forms. -/
theorem extClass_surjective (n : ℕ) (x : extGroup A M (n : ℤ)) :
    ∃ f hf, extClass A M n f hf = x := by
  let e := HomComplex.homologyAddEquiv (cochain A) ((CochainComplex.singleFunctor _ 0).obj M)
    (n : ℤ)
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective (e x)
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z _ (neg_add_cancel (n : ℤ))
    (-((n+1 : ℕ) : ℤ)) (by omega)
  obtain ⟨f, rfl⟩ := (componentEquiv A M n).surjective f
  exact ⟨f, (componentEquiv_closed A M n f).mp hf, e.symm_apply_eq.mpr hz⟩

end SHIGURE.Cotangent
