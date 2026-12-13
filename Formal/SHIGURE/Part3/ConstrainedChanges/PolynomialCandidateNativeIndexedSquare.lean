import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedSheafColumns

/-! # Theory squares on independent generators

## Implementation notes

Use the given theory square at each generator. It is independent
of the columns of the state maps and of the selected context.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open RealizationFamilies PolynomialCandidateNativePins
open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalTheoryIndex P S same) {i j : I}
    (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (φ : i ⟶ j)

local notation "F" => independentDiagramAtShape (same i) D.val D.property
local notation "G" => independentDiagramAtShape (same j) E.val E.property
local notation "πQ" => Quotient.functor S.NamedRelation
local notation "aD" => independentDiagramAtShape_vertexTheory (same i) D.val D.property
local notation "aE" => independentDiagramAtShape_vertexTheory (same j) E.val E.property

omit [Groupoid I] in
/-- Definition 8.5. The actual independent edge has exactly its
prescribed translation in the common presentation. -/
theorem nativeEdge_base (e : S.Edge) :
    ((F).map ((πQ).map e.2.2.toPath)).base ≫ eqToHom (aD e.2.1) =
      eqToHom (aD e.1) ≫ theoryEdgeAtShape (P i) S (same i) e := by
  suffices ∀ (B : PolynomialDiagramSpec k) (h : B.shape = S)
      (C : IndependentMarkedDiagram B T) (law : C.OriginalRelations),
      ((independentDiagramAtShape h C law).map ((πQ).map e.2.2.toPath)).base ≫
          eqToHom (independentDiagramAtShape_vertexTheory h C law e.2.1) =
        eqToHom (independentDiagramAtShape_vertexTheory h C law e.1) ≫ theoryEdgeAtShape B S h e from
    this (P i) (same i) D.val D.property
  intro B h C law
  subst S
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  change ((C.originalExecution law).map
    ((Quotient.functor B.shape.NamedRelation).map e.2.2.toPath)).base = _
  rw [originalExecution_path, Paths.lift_toPath]
  rfl

/-- Base calculation for Theorem 8.6. Matching both vertex arrows to the index comparison of
Definition 8.5 supplies the theory part of generator naturality. -/
theorem nativeIndexedSquare_base (e : S.Edge)
    (f : (F).obj ((πQ).obj e.1) ⟶ (G).obj ((πQ).obj e.1))
    (g : (F).obj ((πQ).obj e.2.1) ⟶ (G).obj ((πQ).obj e.2.1))
    (hf : f.base ≫ eqToHom (aE e.1) = eqToHom (aD e.1) ≫ J.map φ e.1)
    (hg : g.base ≫ eqToHom (aE e.2.1) = eqToHom (aD e.2.1) ≫ J.map φ e.2.1) :
    ((F).map ((πQ).map e.2.2.toPath) ≫ g).base =
      (f ≫ (G).map ((πQ).map e.2.2.toPath)).base := by
  apply (cancel_mono (eqToHom (aE e.2.1))).1
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Category.assoc, hg,
    ← Category.assoc, nativeEdge_base, Category.assoc, ← J.square,
    Category.assoc, nativeEdge_base, ← Category.assoc f.base, hf, Category.assoc]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
