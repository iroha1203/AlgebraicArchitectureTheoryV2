import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSchemePoints

/-! # Actual model and fixed-reduct readout over every relative test scheme

Appendix B.2 uses the structural algebra on actual global sections. The
classified source and target yield the original fixed-model objects on
every algebra over those sections, retaining each complete model and reduct.
-/
universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open CategoryTheory AlgebraicGeometry
variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (T : Over (Spec (CommRingCat.of R))) (p : T ⟶ movingScheme E₀ E₁ d₀ d₁ D)
  (U : Type u) [CommRing U] [Algebra Γ(T.left, ⊤) U]

/-- The source fixed object read from a scheme point retains its complete original actual model. -/
@[simp] theorem movingSchemePointEquiv_sourceFixedModel_model :
    letI := globalSectionsAlgebra T
    ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).sourceFixedModel U).model =
      (movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).source.evaluate U := by
  letI := globalSectionsAlgebra T
  rfl

/-- The target fixed object independently retains its complete actual model. -/
@[simp] theorem movingSchemePointEquiv_targetFixedModel_model :
    letI := globalSectionsAlgebra T
    ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).targetFixedModel U).model =
      (movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).target.evaluate U := by
  letI := globalSectionsAlgebra T
  rfl

/-- The whole actual source reduct is the prescribed data over structural global sections. -/
theorem movingSchemePointEquiv_source_reduct :
    letI := globalSectionsAlgebra T
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    D.sourceNames.val.restrict
      ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).sourceFixedModel U).model.obj =
        ((D.data.baseChange (algebraMap R Γ(T.left, ⊤))).toStructure U) := by
  letI := globalSectionsAlgebra T
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).sourceFixedModel U).fixed

/-- The independently recovered target has exactly the same full prescribed actual reduct. -/
theorem movingSchemePointEquiv_target_reduct :
    letI := globalSectionsAlgebra T
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    D.targetNames.val.restrict
      ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).targetFixedModel U).model.obj =
        ((D.data.baseChange (algebraMap R Γ(T.left, ⊤))).toStructure U) := by
  letI := globalSectionsAlgebra T
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).targetFixedModel U).fixed

/-- The actual model arrow read from the scheme point retains the complete original H family. -/
theorem movingSchemePointEquiv_toModelHom_apply
    (s : sig₀.SortType) (x : Fin (m s) → U) :
    letI := globalSectionsAlgebra T
    ((movingSchemePointEquiv E₀ E₁ d₀ d₁ D T p).change.val.toModelHom U).hom.onSort s x =
      (movingAmbientPointEquiv d₀ d₁ D Γ(T.left, ⊤)
        ((specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D) p).comp
          (Ideal.Quotient.mkₐ R (movingChangeIdeal E₀ E₁ d₀ d₁ D)))).2.2.val.toNatural.app U s x := by
  letI := globalSectionsAlgebra T
  rw [movingSchemePointEquiv_apply]
  exact movingPointEquiv_toModelHom_apply E₀ E₁ d₀ d₁ D
    (specOverPointEquiv T (MovingCoordinateRing E₀ E₁ d₀ d₁ D) p) U s x

end SHIGURE.PolynomialRealizations
