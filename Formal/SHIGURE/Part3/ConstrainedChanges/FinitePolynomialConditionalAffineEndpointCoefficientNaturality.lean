import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointObjectCoefficient

/-! # Coefficient naturality on all original endpoint comparisons

The chart's objects are changed by the original coordinate map. Its Hom
sets are induced from the original endpoint fiber, so the native coefficient
action sends each whole comparison through the proved endpoint object Iso.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals

section Induced

variable {C D X : Type*} [Category C] [Category D]
  (read : X → D) (F : C ⥤ D) (obj : C → X)
  (e : ∀ x, read (obj x) ≅ F.obj x)

/-- Lift the original map into its induced presentation on the specified
objects using the whole comparison at each object. -/
private def inducedTransport : C ⥤ InducedCategory D read where
  obj := obj
  map f := InducedCategory.homMk
    ((F.copyObj (fun x => read (obj x)) (fun x => (e x).symm)).map f)
  map_id x := InducedCategory.hom_ext
    ((F.copyObj (fun x => read (obj x)) (fun x => (e x).symm)).map_id x)
  map_comp f g := InducedCategory.hom_ext
    ((F.copyObj (fun x => read (obj x)) (fun x => (e x).symm)).map_comp f g)

/-- The comparison is natural on every Hom of the induced presentation. -/
private def inducedTransportIso :
    inducedTransport read F obj e ⋙ inducedFunctor read ≅ F :=
  (F.isoCopyObj (fun x => read (obj x)) (fun x => (e x).symm)).symm

end Induced

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U] [Algebra R S] [Algebra R U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R))) (b : S →ₐ[R] U)

/-- The coefficient transport has the entrywise coefficient map on chart
objects and the native transport on all of their original endpoint
comparisons, via the specified source and target comparisons. -/
def chartEndpointCoefficientFunctor :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    ChartGroupoid (S := S) P Q same T edge side a ⥤ ChartGroupoid (S := U) P Q same T edge side a := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  exact inducedTransport (chartEndpointObjectEquiv (S := U) P Q same T edge side a)
    ((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
      endpointCoefficientFunctor P Q same T edge side a b)
    (chartCoefficientPoint P Q same edge side a b)
    (chartEndpointCoefficientObjectIso P Q same T edge side a b)

/-- The chart and its original endpoint presentation commute with
coefficient change as functors on all original endpoint comparisons. -/
def chartEndpointCoefficientNaturality :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    chartEndpointCoefficientFunctor P Q same T edge side a b ⋙
        (chartEndpointEquivalence (S := U) P Q same T edge side a).functor ≅
      (chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
        endpointCoefficientFunctor P Q same T edge side a b := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  exact inducedTransportIso (chartEndpointObjectEquiv (S := U) P Q same T edge side a)
    ((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
      endpointCoefficientFunctor P Q same T edge side a b)
    (chartCoefficientPoint P Q same edge side a b)
    (chartEndpointCoefficientObjectIso P Q same T edge side a b)

/-- The image of an arbitrary comparison has its entire original native
diagram comparison, transported through the two proved diagram equalities. -/
theorem chartEndpointCoefficientFunctor_map_fst :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := U) P Q same T
    ∀ {x y : ChartGroupoid (S := S) P Q same T edge side a} (h : x ⟶ y),
      ((chartEndpointCoefficientFunctor P Q same T edge side a b).map h).hom.fst =
        eqToHom (chartCoefficientPoint_originalDiagram P Q same T edge side a b x) ≫
          (indexedSemanticCoefficientFunctor P Q same T (b.restrictScalars k)).map h.hom.fst ≫
          eqToHom (chartCoefficientPoint_originalDiagram P Q same T edge side a b y).symm := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := U) P Q same T
  intro x y h
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
