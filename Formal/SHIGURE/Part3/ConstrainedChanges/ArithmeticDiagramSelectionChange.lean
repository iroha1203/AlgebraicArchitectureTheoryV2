import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramLawReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticIndexedSelectionRead

/-! # Coefficient change commutes with forgetting selected Law names

## Implementation notes

The full embedding into the original diagrams reflects the change of
coefficients of Theorem 8.6. Comparing vertices separately would omit
the comparisons between different translation indices.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

/-- Compare in the original groupoid and reflect through the full embedding
of the target diagrams. The two object presentations need not coincide. -/
private def reflectSquare {A B C A' B' C' : Type*}
    [Category* A] [Category* B] [Category* C] [Category* A'] [Category* B'] [Category* C']
    (F : A ⥤ B) (G : A' ⥤ B') (i : B ⥤ C) (j : B' ⥤ C')
    (f : A ⥤ A') (g : B ⥤ B') (h : C ⥤ C') (hj : j.FullyFaithful)
    {a : A ⥤ C} {b : A' ⥤ C'} (e : F ⋙ i = a) (d : G ⋙ j = b)
    (s : a ⋙ h ≅ f ⋙ b) (t : i ⋙ h ≅ g ⋙ j) : F ⋙ g ≅ f ⋙ G := by
  subst a b
  exact (hj.whiskeringRight A).preimageIso
    (Functor.associator F g j ≪≫ Functor.isoWhiskerLeft F t.symm ≪≫
      (Functor.associator F i h).symm ≪≫ s ≪≫ (Functor.associator f G j).symm)

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)
  {S : Type u} [CommRing S] [Algebra k S]

  (K : ∀ i v, Set ((L i).Name v))

/-- Both orders of name selection and arbitrary coefficient change agree
on diagrams and all comparisons, including those between different indices. -/
def selectChange (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedSemanticGroupoid (R := S) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    indexedSelectFunctor (R := R) L T K ⋙
      indexedSemanticCoefficientFunctor (fun i => ((L i).select (K i)).compile) Q same
        (index (fun i => (L i).select (K i)) T) b ≅
      indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙
        indexedSelectFunctor (R := S) L T K := by
  let M := fun i => (L i).select (K i)
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => (M i).compile) Q same (index M T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (M i).compile) Q same (index M T)
  exact reflectSquare (indexedSelectFunctor (R := R) L T K)
    (indexedSelectFunctor (R := S) L T K) (allData (R := R) M T) (allData (R := S) M T)
    _ _ (indexedSemanticCoefficientFunctor P Q same T b) (allDataFullyFaithful M T)
    (indexedSelectFunctor_read L T K) (indexedSelectFunctor_read L T K)
    (allDataChange L T b) (allDataChange M T b)

end SHIGURE.ConstrainedChanges.DiagramLaws
