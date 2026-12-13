import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedMarkedExecution

/-! # A vertex transport sends a named pin to the same heterogeneous value -/

universe u v w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- For the pin transport in Theorem 8.6, reduce a functor's action on an object equality to its
identity law. -/
private theorem point_heq_map_eqToHom {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
    {A B : C} (e : A = B) (x : F.obj A) : HEq x (F.map (eqToHom e) x) := by
  subst B
  rw [eqToHom_refl, F.map_id]
  rfl

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = Q} {X : Scheme.{u}} {O : I → Type w}
    {N : Diagrams (X := X) (same := same) O} {J : OriginalTheoryIndex P Q same}
    {marks : NamedPins N} {i : I} {D E : O i}
    {c : Comparison N J ⟨i, D⟩ ⟨i, E⟩}

/-- Locate the component whose equality transport is tested for an unchanged translation index in
Theorem 8.6. -/
private abbrev atVertex (v : Q.Vertex) := (Quotient.functor Q.NamedRelation).obj v

/-- If the original index is identity and the comparison component is a
transport between the two vertex objects, a preserved name has the same
point under that transport. -/
theorem PreservesNamedPins.pin_heq_of_component_eqToHom
    (hc : PreservesNamedPins N J marks c) (hi : c.index = 𝟙 i)
    (n : ℕ) (v : Q.Vertex) (p : (marks.names n v).obj i)
    (e : (N.diagram i D).obj (atVertex v) = (N.diagram i E).obj (atVertex v))
    (hv : c.whole.hom.app (atVertex v) = eqToHom e) :
    HEq (marks.pin ⟨i, D⟩ n v p) (marks.pin ⟨i, E⟩ n v p) := by
  let F := PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf X n)
  have equation := hc n v p
  change F.map (c.whole.hom.app (atVertex v)) (marks.pin ⟨i, D⟩ n v p) =
    marks.pin ⟨i, E⟩ n v ((marks.names n v).map c.index p) at equation
  rw [hv, hi, (marks.names n v).map_id] at equation
  exact (point_heq_map_eqToHom F e (marks.pin ⟨i, D⟩ n v p)).trans (heq_of_eq equation)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
