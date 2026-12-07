import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContext

/-! # Authored support for original external endpoint comparisons

The supported quotient action at the fixed endpoint keeps the two original
derivation trees of each relevant identification of authored representatives.
The full native triangle is derived from the actual original comparison.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams

section Reflection

variable {P Q : PrimitivePresentation.{u}}
  {U : DeclarationContext P} {V : DeclarationContext Q}
  {J : Interpretation P.theory Q.theory}

/-- The authored representative has the reflexive comparison using the
same original translated formula at each primitive. -/
private def endpointRepresentativeRefl : ComparisonWitness J J where
  sorts := rfl
  operation _op := ⟨Derivation.refl _, Derivation.refl _⟩
  relation _r := ⟨Derivation.refl _, Derivation.refl _⟩
  partialDomain _p := ⟨Derivation.refl _, Derivation.refl _⟩

/-- A reflexive derivation uses the declarations of its original formula. -/
private theorem endpointReflDerivation_supported {Γ : List Q.signature.SortType}
    (p : Formula Q.signature Γ) (kept : Declaration.formulaSupport p ⊆ V.declarations) :
    Declaration.derivation (Derivation.refl (T := Q.theory) p) ⊆ V.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula p ∪ Declaration.formula p) ∪ ∅) ⊆ _
  simpa only [Set.union_empty, Set.union_assoc, Set.union_self] using kept

/-- The supported representative already supports its reflexive comparison. -/
private theorem endpointRepresentativeRefl_supported
    (support : RepresentativeSupported J U V) :
    ComparisonSupported (endpointRepresentativeRefl (J := J)) U V where
  operation op kept :=
    ⟨endpointReflDerivation_supported _ (support.operations op kept),
      endpointReflDerivation_supported _ (support.operations op kept)⟩
  relation r kept :=
    ⟨endpointReflDerivation_supported _ (support.relations r kept),
      endpointReflDerivation_supported _ (support.relations r kept)⟩
  partialDomain p kept :=
    ⟨endpointReflDerivation_supported _ (support.domains p kept),
      endpointReflDerivation_supported _ (support.domains p kept)⟩

end Reflection

section Support

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (A : IndexedContextInput P Q same T U) (j : I) (v : Q.Vertex)

local notation "raw" => indexedOriginalRepresentative P Q same T U A
local notation "vert" => originalVertexFromShape P Q same
local notation "Torig" => T.theory.toTheoryIndex.theory v

/-- The original supported identifications of the chosen representatives
at a fixed target index. Their inputs are equalities in the original
quotient theory, independent of any external state. -/
def IndexedEndpointQuotientSupport : Prop :=
  ∀ (i : I) (f g : i ⟶ j), (Torig).map f = (Torig).map g →
    Nonempty {w : ComparisonWitness
      (crossDiagramInterpretation (raw f v))
      (crossDiagramInterpretation (raw g v)) //
      ComparisonSupported w (U i (vert i v)) (U j (vert j v))}

/-- If the original quotient action distinguishes arrows into the fixed
index, its existing representative support already supplies the comparison
trees. This includes the singleton translation case. -/
theorem indexedEndpointQuotientSupport_of_injective
    (injective : ∀ i, Function.Injective (fun f : i ⟶ j => (Torig).map f)) :
    IndexedEndpointQuotientSupport P Q same T U A j v := by
  intro i f g sameBase
  have sameIndex := injective i sameBase
  cases sameIndex
  exact ⟨⟨endpointRepresentativeRefl,
    endpointRepresentativeRefl_supported
      (A.supported.representative ((indexPathVertex (I := I) Q v).map f))⟩⟩

end Support

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

local notation "ctxIso" => indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
local notation "ctxVertex" => indexedContextVertexIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

/-- Unequal retained quotient arrows obstruct all supported comparison
witnesses of a pair with equal original quotient arrows. -/
theorem not_indexedEndpointQuotientSupport_of_retained_ne
    (A : IndexedContextInput P Q same T U) {i j : I} {f g : i ⟶ j} (v : Q.Vertex)
    (original : (T.theory.toTheoryIndex.theory v).map f = (T.theory.toTheoryIndex.theory v).map g)
    (retained :
      (indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A).map f v ≠
      (indexedContextOriginalTheoryIndex P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A).map g v) :
    ¬ IndexedEndpointQuotientSupport P Q same T U A j v := by
  intro supported
  obtain ⟨⟨witness, treesSupported⟩⟩ := supported i f g original
  exact retained (indexedContextTheoryMap_eq_of_supportedComparison P Q same T U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A v witness treesSupported)

/-- The actual original endpoint triangle gives the original quotient
identification. Its authored support restricts the same arbitrary whole
comparison together with its external identification. -/
theorem indexedContextExternalEndpointIso_comparison_of_quotientSupport
    (A : IndexedContextInput P Q same T U)
    {X Y Z : IndexedSemanticDiagram P (R := R)}
    (γ : PolynomialIndexedNativeComparisons.Comparison T.theory.toTheoryIndex
      (T.nativeData (R := R)) X Y)
    (φX : X.1 ⟶ Z.1) (φY : Y.1 ⟶ Z.1) (v : Q.Vertex)
    (supported : IndexedEndpointQuotientSupport P Q same T U A Z.1 v)
    (αX : totalAtShape (P X.1) Q (same X.1) X.2 v ≅ totalAtShape (P Z.1) Q (same Z.1) Z.2 v)
    (αY : totalAtShape (P Y.1) Q (same Y.1) Y.2 v ≅ totalAtShape (P Z.1) Q (same Z.1) Z.2 v)
    (baseX : αX.hom.base = (T.theory.toTheoryIndex.theory v).map φX)
    (baseY : αY.hom.base = (T.theory.toTheoryIndex.theory v).map φY)
    (original : (γ.vertexIso v).hom ≫ αY.hom = αX.hom) :
    (ctxVertex A γ v).hom ≫ (ctxIso A φY v Y.2 Z.2 αY baseY).hom =
      (ctxIso A φX v X.2 Z.2 αX baseX).hom := by
  have quotient := congrArg (fun h => h.base) original
  change (γ.vertexIso v).hom.base ≫ αY.hom.base = αX.hom.base at quotient
  rw [γ.vertex_base v, baseY, baseX, ← (T.theory.toTheoryIndex.theory v).map_comp] at quotient
  obtain ⟨⟨witness, treesSupported⟩⟩ := supported X.1 (γ.index ≫ φY) φX quotient
  exact indexedContextExternalEndpointIso_comparison P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A γ φX φY v αX αY baseX baseY
    witness treesSupported original

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
