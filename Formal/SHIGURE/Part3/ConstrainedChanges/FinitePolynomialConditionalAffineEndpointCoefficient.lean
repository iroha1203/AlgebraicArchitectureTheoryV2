import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineConsumer
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeFixedCoefficientNormalization

/-! # Normalized coefficient transport of the original conditional endpoint

The two coefficient legs come from the same native coefficient action used by
the original full diagram comparisons. The fixed realization is normalized
by the owning coefficient compositor applied to the same model over R.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialIndexedCoefficients

section Fixed

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U] [Algebra R S] [Algebra R U]

/-- The actual coefficient compositors identify extension via S with the
direct extension of the same fixed realization over R. -/
def fixedAtTestCoefficientIso (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
    (b : S →ₐ[R] U) :
    (totalFunctor b.toRingHom).core.obj (fixedAtTest (S := S) a) ≅ fixedAtTest (S := U) a :=
  Core.isoMk (FinitePolynomialEndpointAbsolute.normalizedTotalCoefficientIso
    polynomialCoefficientFamily (CommRingCat.ofHom (algebraMap R S))
    (CommRingCat.ofHom b.toRingHom) (CommRingCat.ofHom (algebraMap R U))
    (CommRingCat.hom_ext (RingHom.ext fun r => b.commutes r)) a.of)

/-- Project the same total coefficient compositor from the core comparison. -/
theorem fixedAtTestCoefficientIso_hom (a : TotalCategory (polynomialTotalSemantics R))
    (b : S →ₐ[R] U) :
    ((fixedAtTestCoefficientIso ⟨a⟩ b).hom).iso.hom =
      (FinitePolynomialEndpointAbsolute.normalizedTotalCoefficientIso
        polynomialCoefficientFamily (CommRingCat.ofHom (algebraMap R S))
        (CommRingCat.ofHom b.toRingHom) (CommRingCat.ofHom (algebraMap R U))
        (CommRingCat.hom_ext (RingHom.ext fun r => b.commutes r)) a).hom := rfl

end Fixed

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

/-- The selected original endpoint commutes with the native coefficient
action on every full diagram comparison. Its comparison is the owning
vertex equality, on either side of the original edge. -/
def endpointCoefficientIso (b : S →ₐ[k] U) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    indexedSemanticCoefficientFunctor P Q same T b ⋙
        FinitePolynomialConditional.endpoint (R := U) P Q same T edge side ≅
      FinitePolynomialConditional.endpoint (R := S) P Q same T edge side ⋙
        (totalFunctor b.toRingHom).core := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  let v := selectedVertex Q edge side
  refine NatIso.ofComponents (fun D => Core.isoMk ?_) ?_
  · cases side <;> exact eqToIso (vertexEquality P Q same b D v)
  · intro D E γ
    apply Core.hom_ext
    cases side <;>
      change (PolynomialIndexedCoefficients.vertexIso P Q same T b γ v).hom ≫
          eqToHom (vertexEquality P Q same b E v) =
        eqToHom (vertexEquality P Q same b D v) ≫ (totalFunctor b.toRingHom).map (γ.vertexIso v).hom
    all_goals
      rw [PolynomialIndexedCoefficients.vertexIso_hom]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable [Algebra R S] [Algebra R U] [IsScalarTower k R S] [IsScalarTower k R U]
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))

/-- Transport all original selected endpoint identifications and comparisons
over an R-algebra map using the original native diagram coefficient action. -/
def endpointCoefficientFunctor (b : S →ₐ[R] U) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
        (fixedAtTest (S := S) a) ⥤
      EndpointFiber (FinitePolynomialConditional.endpoint (R := U) P Q same T edge side)
        (fixedAtTest (S := U) a) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  exact endpointFiberMap (indexedSemanticCoefficientFunctor P Q same T (b.restrictScalars k))
    (totalFunctor b.toRingHom).core (endpointCoefficientIso P Q same T edge side (b.restrictScalars k))
    (fixedAtTest (S := S) a) (fixedAtTest (S := U) a) (fixedAtTestCoefficientIso a b)

/-- For a chart object, the transported identification is the original
full identification composed with the source and fixed-target comparisons. -/
theorem chartEndpointCoefficient_identification (b : S →ₐ[R] U)
    (x : ChartPoint (R := R) (S := S) P Q same edge side a) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    let y := chartEndpointObjectEquiv (S := S) P Q same T edge side a x
    ((endpointCoefficientFunctor P Q same T edge side a b).obj y).iso =
      (endpointCoefficientIso P Q same T edge side (b.restrictScalars k)).app y.fst ≪≫
        (totalFunctor b.toRingHom).core.mapIso y.iso ≪≫ fixedAtTestCoefficientIso a b := rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
