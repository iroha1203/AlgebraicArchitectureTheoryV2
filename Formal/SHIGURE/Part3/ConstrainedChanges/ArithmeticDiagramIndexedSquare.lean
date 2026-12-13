import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedComponents

/-! # Comparison of the two indexed coefficient actions -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)

open PolynomialIndexedCoefficients
variable (b : R →ₐ[k] S)

/-- The underlying indexed comparisons determine equality between arrows
of the full subgroupoid at equal endpoints. -/
private theorem full_heq {C : Type*} [Category* C] {p : ObjectProperty C}
    {X Y X' Y' : p.FullSubcategory} (e : X = X') (d : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : HEq f.hom g.hom) : HEq f g := by
  subst X'
  subst Y'
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))

/-- The original coefficient functor and the compiled one agree on all
indexed diagrams and all native comparisons, with the same vertex transports. -/
def indexedReadChange :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    indexedRead (R := R) L T ⋙ indexedChange L T b ≅
      indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙
        indexedRead (R := S) L T := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  have h := indexedRead_obj L T b
  refine eqToIso (Functor.hext h ?_)
  intro X Y a
  refine full_heq (h X) (h Y) ?_
  refine PolynomialIndexedNativeComparisons.Comparison.hext
    (N := T.nativeData (R := S))
    (congrArg ObjectProperty.FullSubcategory.obj (h X))
    (congrArg ObjectProperty.FullSubcategory.obj (h Y)) (indexedRead_index L T b a) ?_
  intro v
  exact (indexedRead_first L T b a v).trans
    ((indexedRead_middle L T b a v).trans (indexedRead_second L T b a v))

end SHIGURE.ConstrainedChanges.DiagramLaws
