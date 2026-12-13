import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramNativeRestriction

/-! # Vertex readout for an arbitrary functor on total models -/

universe u w z
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

open CategoryTheory SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations PolynomialTotalTerminals

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} {T : TheoryIndex (I := I) Q}
  {O : I → Type w} {A : I → Type z}
  (N : NativeData (R := R) T O) (f : ∀ i, A i → O i)


/-- The vertex arrow is unchanged under restriction. Applying a functor to
the original vertex or to the restricted one therefore gives the same map. -/
theorem NativeData.readObjects_vertex {C : Type*} [Category* C]
    (F : TotalCategory (polynomialTotalSemantics R) ⥤ C)
    (B : (Σ i, O i) → Prop) (p : ∀ D, B (restrictObject f D)) :
    letI := groupoid T N
    letI := groupoid T (N.restrictObjects f)
    ∀ {X Y : Σ i, A i} (a : X ⟶ Y) (v : Q.Vertex),
      HEq (F.map (((N.readObjects f B p).map a).hom.vertexIso v).hom)
        (F.map (a.vertexIso v).hom) := by
  letI := groupoid T N
  letI := groupoid T (N.restrictObjects f)
  intro X Y a v
  rfl

end SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons
