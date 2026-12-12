import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraEffective

/-! # Original extra conditions in scalar and actual sections coordinates for Definition 8.5 -/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

open MvPolynomial

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {P : PolynomialDiagramSpec k} {x : P.RawData R}

/-- Passing through an actual coefficient ring isomorphism reflects all
the original evaluated equations and units. -/
theorem OriginalExtraConditions.of_ringEquiv (f : R →ₐ[k] S) (e : R ≃+* S)
    (he : ∀ r, f r = e r) (h : (x.mapCoefficients f).OriginalExtraConditions) :
    x.OriginalExtraConditions where
  equation i := by
    apply e.injective
    calc
      e (aeval x.coordinates (P.extraEquation i)) =
          f (aeval x.coordinates (P.extraEquation i)) := (he _).symm
      _ = aeval (x.mapCoefficients f).coordinates (P.extraEquation i) :=
        (x.mapCoefficients_aeval f _).symm
      _ = e 0 := (h.equation i).trans (map_zero e).symm
  unit i := by
    have u := h.unit i
    rw [x.mapCoefficients_aeval, he] at u
    have result := u.map e.symm.toMonoidHom
    change IsUnit (e.symm (e (aeval x.coordinates (P.unitValue i)))) at result
    exact (congrArg (fun a : R => IsUnit a)
      (e.symm_apply_apply (aeval x.coordinates (P.unitValue i)))).mp result

end SHIGURE.SemanticChanges.CompletionCandidates.PolynomialDiagramSpec.RawData

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {q : Spec (.of R) ⟶ T.left} (t : A.OriginalAffineTest q)

/-- A scalar atlas certificate also certifies its actual affine sections
readout under the canonical Gamma-Spec isomorphism. -/
theorem framedExtraConditions_of_scalar (h : OriginalAffineTest.ExtraConditions A t) :
    letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
    (A.framedExtraTest t).readout.OriginalExtraConditions := by
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  let f := extraTestΓSpecAlgHom (T := T) q
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  change (OriginalAffineTest.readout A t).OriginalExtraConditions at h
  have h' : ((A.framedExtraTest t).readout.mapCoefficients f).OriginalExtraConditions :=
    (congrArg (fun x : P.RawData R => x.OriginalExtraConditions) (A.framedExtraTest_readout t)).mpr h
  exact h'.of_ringEquiv f e (fun _ => rfl)

/-- The scalar and actual sections tests have equivalent equation and
unit conditions in the same original frame. -/
theorem framedExtraConditions_iff :
    letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
    (A.framedExtraTest t).readout.OriginalExtraConditions ↔ OriginalAffineTest.ExtraConditions A t := by
  letI : Algebra k Γ(Spec (.of R), ⊤) := SHIGURE.globalSectionsAlgebra (extraTestOver (T := T) q)
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  refine ⟨fun h => ?_, A.framedExtraConditions_of_scalar t⟩
  change (OriginalAffineTest.readout A t).OriginalExtraConditions
  exact (congrArg (fun x : P.RawData R => x.OriginalExtraConditions) (A.framedExtraTest_readout t)).mp
    (h.mapCoefficients (extraTestΓSpecAlgHom (T := T) q))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
