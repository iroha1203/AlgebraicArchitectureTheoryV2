import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms

/-! # Comparing a transported vertex arrow with its original coefficient image -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)

open PolynomialIndexedCoefficients PolynomialIndexedNativeComparisons

/-- Strip only the endpoint equalities of a transported arrow. -/
private theorem uncast {C : Type*} [Category* C] {A B X Y : C} (e : A = X) (f : B = Y)
    (g : X ⟶ Y) : HEq (eqToHom e ≫ g ≫ eqToHom f.symm) g := by
  subst A
  subst B
  simp

/-- The indexed vertex arrow is the given total coefficient functor on
the original native comparison, up to the proved endpoint identifications. -/
theorem change_vertex (b : R →ₐ[k] S)
    {D E : IndexedSemanticDiagram P (R := R)}
    (a : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E)
    (v : Q.Vertex) :
    HEq (PolynomialIndexedCoefficients.vertexIso P Q same T b a v).hom
      ((totalFunctor b.toRingHom).map (a.vertexIso v).hom) := by
  rw [vertexIso_hom]
  exact uncast (vertexEquality P Q same b D v) (vertexEquality P Q same b E v) _

end SHIGURE.ConstrainedChanges.DiagramLaws
