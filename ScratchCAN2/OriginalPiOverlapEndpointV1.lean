import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport

/-! # Original Pi GL comparisons on arbitrary scheme overlaps

An original coordinate point is realized on its own spectrum. On an
arbitrary overlap, the Gamma-Spec adjunction supplies the original
coefficient maps. The supplied original GL matrices compare the coefficient
changes of those two points. Existing spectrum classification constructs
the lawful endpoint, which is pulled back and transported to the two
original scheme pullbacks. No descended object, overlap endpoint or new
primitive preservation proof is an input.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

/-- Equality of the two whole native models transports their lawful GL
isomorphism while retaining its original forward and inverse state families. -/
private def transportNativeIso
    {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A A' B B' : NaturalModel R T rank}
    (ha : A = A') (hb : B = B') (c : NaturalLinearModelIso A' B') :
    NaturalLinearModelIso A B := by
  cases ha
  cases hb
  exact c

/-- Whole model equality transports the same actual pullback object;
its source morphism equality is the original scheme equation. -/
private def modelPullbackCongr
    {X Y : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) {f g : Y ⟶ X} (same : f = g) :
    A.pullback f ≅ A.pullback g :=
  eqToIso (congrArg (fun h : Y ⟶ X => A.pullback h) same)

/-- The Gamma-Spec unit factors every original map to an affine spectrum
through its original global-section ring map. -/
theorem originalAffineFactor {Y : Scheme.{u}} {R : CommRingCat.{u}}
    (p : Y ⟶ Spec R) :
    Y.toSpecΓ ≫ Spec.map (SHIGURE.specGlobalHom p) = p := by
  change ΓSpec.adjunction.unit.app Y ≫ Scheme.Spec.map (SHIGURE.specGlobalHom p).op = p
  rw [← Adjunction.homEquiv_apply]
  exact SHIGURE.specGlobalHom.symm_apply_apply p

section SpectrumEndpoint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R)) (y : P.chart.Point (R := S))
  (f : R →ₐ[k] U) (g : S →ₐ[k] U)
  (c : WholeDiagramMatrixComparison
    ((P.chartPointCandidateEquiv x).mapCoefficients f).toSemantic
    ((P.chartPointCandidateEquiv y).mapCoefficients g).toSemantic)

/-- The original coefficient-changed GL comparison generates the lawful
endpoint between the actual pullbacks of the two original vertex models. -/
def affineEndpoint (v : P.shape.Vertex) :
    SheafPolynomialEndpointIso (Interpretation.identity (P.theory v))
      ((Realization.model (native P x) v).pullback (Spec.map (CommRingCat.ofHom f.toRingHom)))
      ((Realization.model (native P y) v).pullback (Spec.map (CommRingCat.ofHom g.toRingHom))) := by
  let A := Realization.model (native P x) v
  let B := Realization.model (native P y) v
  let a := canonicalPulledFrame (P.rank v) A.str.carrier (Realization.frame (native P x) v)
    (Spec.map (CommRingCat.ofHom f.toRingHom))
  let b := canonicalPulledFrame (P.rank v) B.str.carrier (Realization.frame (native P y) v)
    (Spec.map (CommRingCat.ofHom g.toRingHom))
  have first := SheafPolynomialModel.toSpecNaturalModel_pullback (R := R) (R' := U)
    (T := P.theory v) (rank := P.rank v) (P.degree v) A (Realization.frame (native P x) v) f.toRingHom
  have second := SheafPolynomialModel.toSpecNaturalModel_pullback (R := S) (R' := U)
    (T := P.theory v) (rank := P.rank v) (P.degree v) B (Realization.frame (native P y) v) g.toRingHom
  have source := first.trans ((congrArg
    (fun M : NaturalModel R (P.theory v) (P.rank v) => M.baseChange f.toRingHom)
    (Realization.model_recovers (native P x) v)).trans
      (CandidateDiagram.mapCoefficients_model (P.chartPointCandidateEquiv x) f v).symm)
  have target := second.trans ((congrArg
    (fun M : NaturalModel S (P.theory v) (P.rank v) => M.baseChange g.toRingHom)
    (Realization.model_recovers (native P y) v)).trans
      (CandidateDiagram.mapCoefficients_model (P.chartPointCandidateEquiv y) g v).symm)
  exact (specFreeChartEndpointIsoEquiv (R := U) (T := P.theory v) (rank := P.rank v)
    (P.degree v) (P.degree v)
    (A.pullback (Spec.map (CommRingCat.ofHom f.toRingHom)))
    (B.pullback (Spec.map (CommRingCat.ofHom g.toRingHom))) a b).symm
      (transportNativeIso source target (c.toNative.vertexIso v))

end SpectrumEndpoint

section ArbitraryOverlap
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R)) (y : P.chart.Point (R := S))
  (T : Over (Spec (.of k)))
  (p : T ⟶ SHIGURE.specOver (k := k) R) (q : T ⟶ SHIGURE.specOver (k := k) S)

/-- The actual arbitrary-scheme overlap endpoint is constructed from the
original coefficient-changed GL comparison. Its two models are the same
original local models pulled by the originally supplied scheme maps. -/
def endpoint
    (c : letI := SHIGURE.globalSectionsAlgebra T
      WholeDiagramMatrixComparison
        ((P.chartPointCandidateEquiv x).mapCoefficients (SHIGURE.specOverPointEquiv T R p)).toSemantic
        ((P.chartPointCandidateEquiv y).mapCoefficients (SHIGURE.specOverPointEquiv T S q)).toSemantic)
    (v : P.shape.Vertex) :
    SheafPolynomialEndpointIso (Interpretation.identity (P.theory v))
      ((Realization.model (native P x) v).pullback p.left)
      ((Realization.model (native P y) v).pullback q.left) := by
  letI := SHIGURE.globalSectionsAlgebra T
  let f := SHIGURE.specOverPointEquiv T R p
  let g := SHIGURE.specOverPointEquiv T S q
  let A := Realization.model (native P x) v
  let B := Realization.model (native P y) v
  have sourceFactor : T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.toRingHom) = p.left :=
    originalAffineFactor p.left
  have targetFactor : T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.toRingHom) = q.left :=
    originalAffineFactor q.left
  let source := (A.pullbackCompIso (Spec.map (CommRingCat.ofHom f.toRingHom)) T.left.toSpecΓ ≪≫
    modelPullbackCongr A sourceFactor).symm
  let target := (B.pullbackCompIso (Spec.map (CommRingCat.ofHom g.toRingHom)) T.left.toSpecΓ ≪≫
    modelPullbackCongr B targetFactor).symm
  exact SheafPolynomialEndpointIso.conjugateByModelIso source target
    ((affineEndpoint P x y f g c v).pullback T.left.toSpecΓ)

end ArbitraryOverlap
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
