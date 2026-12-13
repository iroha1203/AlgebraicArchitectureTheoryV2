import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSelectedEndpointArrow

/-! # The external endpoint on the inverse translation

## Implementation notes

The theory component on the inverse is forced by the original
native identification. No second support assumption is needed.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
  (J : OriginalDiagramIndex P S same)

open RealizationFamilies PolynomialCandidateNativePins
variable {i j : I} (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (φ : i ⟶ j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v
local notation "D0" => independentDiagramAtShape (same i) D.val D.property
local notation "E0" => independentDiagramAtShape (same j) E.val E.property
local notation "vD" => independentDiagramAtShape_vertexTheory (same i) D.val D.property v
local notation "vE" => independentDiagramAtShape_vertexTheory (same j) E.val E.property v

/-- In Construction 8.8 the inverse of an external identification
over a supported translation lies over the inverse index. -/
theorem externalEndpoint_inverse (α : (D0).obj w ≅ (E0).obj w)
    (base : α.hom.base ≫ eqToHom vE = eqToHom vD ≫ J.theory.map φ v) :
    α.inv.base ≫ eqToHom vD = eqToHom vE ≫ J.theory.map (Groupoid.inv φ) v := by
  have h : α.inv.base ≫ α.hom.base = 𝟙 _ :=
    congrArg (fun t : (E0).obj w ⟶ (E0).obj w => t.base) α.inv_hom_id
  have g : J.theory.map φ v ≫ J.theory.map (Groupoid.inv φ) v = 𝟙 _ := by
    rw [← J.theory.map_comp, Groupoid.comp_inv, J.theory.map_id]
  calc
    _ = α.inv.base ≫ eqToHom vD ≫ J.theory.map φ v ≫ J.theory.map (Groupoid.inv φ) v := by
      rw [g, Category.comp_id]
    _ = _ := by
      rw [← Category.assoc (eqToHom vD), ← base, ← Category.assoc,
        ← Category.assoc, h, Category.id_comp]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
