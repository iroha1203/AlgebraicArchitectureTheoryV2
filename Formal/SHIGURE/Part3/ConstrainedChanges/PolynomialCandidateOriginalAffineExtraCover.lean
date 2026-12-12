import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraCoefficientIso

/-! # Detecting Definition 8.5 on the actual pullbacks of one affine test -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialEvaluationChart

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {q : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest q)

/-- In the frame of the original test, reflection uses the actual
pullback of every primitive, edge and parameter in Theorem 8.6. -/
theorem originalAffineExtra_iff_of_cover
    (cover : FppfCover.{u,v} (extraTestOver (T := T) q).left)
    (affine : ∀ j : cover.I₀, IsAffine (cover.X j)) :
    OriginalAffineTest.ExtraConditions A t ↔
      ∀ j : cover.I₀,
        letI := affine j
        letI : Algebra k Γ(cover.X j, ⊤) := SHIGURE.globalSectionsAlgebra (coverTest (extraTestOver (T := T) q) cover j)
        ((A.framedExtraTest t).pullback (cover.f j)).readout.OriginalExtraConditions := by
  let U := extraTestOver (T := T) q
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra U
  refine (A.framedExtraConditions_iff t).symm.trans ?_
  constructor
  · intro h j
    letI := affine j
    letI : Algebra k Γ(cover.X j, ⊤) := SHIGURE.globalSectionsAlgebra (coverTest U cover j)
    let f : Γ(Spec (.of R), ⊤) →ₐ[k] Γ(cover.X j, ⊤) := SHIGURE.globalSectionsMap (coverTestMap U cover j)
    rw [(A.framedExtraTest t).readout_pullback (cover.f j) f rfl]
    exact h.mapCoefficients f
  · intro h
    apply originalExtraConditions_of_fppf P U cover (A.framedExtraTest t).readout
    intro j
    letI := affine j
    letI : Algebra k Γ(cover.X j, ⊤) := SHIGURE.globalSectionsAlgebra (coverTest U cover j)
    let f : Γ(Spec (.of R), ⊤) →ₐ[k] Γ(cover.X j, ⊤) := SHIGURE.globalSectionsMap (coverTestMap U cover j)
    exact (A.framedExtraTest t).readout_pullback (cover.f j) f rfl ▸ h j

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
