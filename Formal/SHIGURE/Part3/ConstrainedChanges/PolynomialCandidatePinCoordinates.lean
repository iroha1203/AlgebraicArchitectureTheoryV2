import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartChanges

/-! # Original pin maps in the existing all-algebra frame coordinates

The two maps of a pin equation are classified by the existing rectangular
sheaf-map matrices. This consumer reads the same maps on every coefficient
algebra. It introduces no chosen point action or preservation certificate.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open scoped Matrix

/-- Composition of original independently framed maps has the existing
native matrix product; the frame cancels before any model is inserted. -/
theorem polynomialCandidateFramedMap_comp {X : Scheme.{u}}
    {A B C : X.Modules} {l m n : ℕ}
    (a : RealizationFamilies.Marked.freeModuleSheaf X l ≅ A)
    (b : RealizationFamilies.Marked.freeModuleSheaf X m ≅ B)
    (c : RealizationFamilies.Marked.freeModuleSheaf X n ≅ C)
    (H : A ⟶ B) (K : B ⟶ C) :
    freeChartLinearMapMatrixEquiv a c (H ≫ K) =
      freeChartLinearMapMatrixEquiv b c K * freeChartLinearMapMatrixEquiv a b H := by
  rw [freeChartLinearMapMatrixEquiv_apply, freeChartLinearMapMatrixEquiv_apply,
    freeChartLinearMapMatrixEquiv_apply,
    ← freeSheafLinearMapMatrix_comp X l m n]
  apply congrArg (freeSheafLinearMapMatrixEquiv X l n)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Every original module-pin equation is exactly its full-vector equation
on all algebras over the original spectrum coefficient ring. The coefficient
normalization is the existing ΓSpecIso and equality is reflected by the
existing rectangular matrix classification. -/
theorem polynomialCandidatePin_iff_allAlgebraVectors
    {R : Type u} [CommRing R]
    {A B : (Spec (.of R)).Modules} {l m n : ℕ}
    (a : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) m ≅ A)
    (b : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) n ≅ B)
    (H : A ⟶ B)
    (source : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) l ⟶ A)
    (target : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) l ⟶ B) :
    source ≫ H = target ↔
      ∀ (K : Type u) [CommRing K] [Algebra R K] (x : Fin l → K),
        (freeChartLinearMapMatrixEquiv a b H).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
          ((freeChartLinearMapMatrixEquiv (Iso.refl _) a source).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ x) =
        (freeChartLinearMapMatrixEquiv (Iso.refl _) b target).map
          ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ x := by
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have composite := polynomialCandidateFramedMap_comp (Iso.refl _) a b source H
  constructor
  · intro h K _ _ x
    have matrices := congrArg (freeChartLinearMapMatrixEquiv (Iso.refl _) b) h
    rw [composite] at matrices
    have mapped := congrArg (fun M => M.map ((algebraMap R K).comp e.toRingHom) *ᵥ x) matrices
    simpa only [Matrix.map_mul, Matrix.mulVec_mulVec] using mapped
  · intro h
    apply (freeChartLinearMapMatrixEquiv (Iso.refl _) b).injective
    rw [composite]
    have normalized :
        (freeChartLinearMapMatrixEquiv a b H *
            freeChartLinearMapMatrixEquiv (Iso.refl _) a source).map e =
          (freeChartLinearMapMatrixEquiv (Iso.refl _) b target).map e := by
      apply Matrix.mulVec_injective
      funext x
      simpa only [Matrix.map_mul, Matrix.mulVec_mulVec, Algebra.algebraMap_self,
        RingHom.id_comp] using h R x
    ext p q
    exact e.injective (congrFun (congrFun normalized p) q)

/-- A retained parameter is a section, so its original rank-one pin is
preserved exactly when its original value is preserved on every algebra.
Linearity derives the all-vector condition; no extra parameter action is input. -/
theorem polynomialCandidateParameterPin_iff_allAlgebraValues
    {R : Type u} [CommRing R]
    {A B : (Spec (.of R)).Modules} {m n : ℕ}
    (a : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) m ≅ A)
    (b : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) n ≅ B)
    (H : A ⟶ B)
    (source : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ A)
    (target : RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) 1 ⟶ B) :
    source ≫ H = target ↔
      ∀ (K : Type u) [CommRing K] [Algebra R K],
        (freeChartLinearMapMatrixEquiv a b H).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
          ((freeChartLinearMapMatrixEquiv (Iso.refl _) a source).map
            ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
              (fun _ : Fin 1 => 1)) =
        (freeChartLinearMapMatrixEquiv (Iso.refl _) b target).map
          ((algebraMap R K).comp (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom) *ᵥ
            (fun _ : Fin 1 => 1) := by
  rw [polynomialCandidatePin_iff_allAlgebraVectors a b H source target]
  constructor
  · intro h K _ _
    exact h K (fun _ => 1)
  · intro h K _ _ x
    have scalar : x = x 0 • (fun _ : Fin 1 => (1 : K)) := by
      funext j
      have unique : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [scalar]
    simp only [Matrix.mulVec_smul]
    exact congrArg (fun y => x 0 • y) (h K)

end SHIGURE.ConstrainedChanges
