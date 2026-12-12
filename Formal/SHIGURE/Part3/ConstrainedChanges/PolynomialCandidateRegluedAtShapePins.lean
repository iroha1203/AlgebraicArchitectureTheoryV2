import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRegluedAtShape

/-! # Recovery of the four families of original names

## Implementation notes

The comparison equations of Theorem 8.6 use fixed source bases and
shared incidence names even when their ambient sorts coincide.
Check equality of the labelled module maps at their actual arities.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateIndependent PolynomialIndexedOriginalDiagrams PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidatePointPairwise PolynomialCandidateNativePins
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- For Theorem 8.6 lift a column equation to equality of the labelled module points. -/
private theorem column (z : P.shape.Vertex) (s : (P.signature z).SortType)
    {M : T.left.Modules} (p : M ⟶ ((A.regluedDiagram law U tests).model z).str.carrier s)
    (q : M ⟶ (A.model z).str.carrier s)
    (h : p ≫ (A.actualHomAtlas_modelIso (affineAtlasCover U) z).hom.onSort s = q) :
    map M ((A.regluedDiagram_executionIso law U tests).hom.app
      ((Quotient.functor P.shape.NamedRelation).obj z)) ⟨s, p⟩ = ⟨s, q⟩ := by
  subst q
  exact A.regluedDiagram_map law U tests z s p

/-- For the marked comparisons of Theorem 8.6 this step uses
the prescribed frame at the source of a shared incidence from Definition 8.5. -/
theorem regluedAtShape_sharedSource (v : S.Vertex) (p : SharedSourceNames P S same v) :
    map (Marked.freeModuleSheaf T.left (rankAtShape P S same v (sharedSourceSort P S same v p)))
      ((regluedAtShape same A law U tests).hom.app ((Quotient.functor S.NamedRelation).obj v))
      (independentSharedSourcePin same (A.regluedDiagram law U tests) (A.regluedDiagram_relations law U tests) v p) =
        independentSharedSourcePin same A law v p := by
  cases same
  let s := sharedSourceSort P P.shape rfl v p
  have hs : IsOriginalSharedSort P v s := Or.inl ⟨p, rfl⟩
  exact column A law U tests v s _ _ (A.regluedDiagram_shared law U tests v s hs)

/-- For the marked comparisons of Theorem 8.6 this step uses
the given shared frame on the translated target sort from Definition 8.5. -/
theorem regluedAtShape_sharedTarget (v : S.Vertex) (p : SharedTargetNames P S same v) :
    map (Marked.freeModuleSheaf T.left (rankAtShape P S same v (sharedTargetSort P S same v p)))
      ((regluedAtShape same A law U tests).hom.app ((Quotient.functor S.NamedRelation).obj v))
      (independentSharedTargetPin same (A.regluedDiagram law U tests) (A.regluedDiagram_relations law U tests) v p) =
        independentSharedTargetPin same A law v p := by
  cases same
  let s := sharedTargetSort P P.shape rfl v p
  have hs : IsOriginalSharedSort P v s := Or.inr ⟨p, rfl⟩
  exact column A law U tests v s _ _ (A.regluedDiagram_shared law U tests v s hs)

/-- For the marked comparisons of Theorem 8.6 this step uses
the free source frame of each individual fixed identification from Definition 8.5. -/
theorem regluedAtShape_fixed (v : S.Vertex) (p : FixedNames P S same v) :
    map (Marked.freeModuleSheaf T.left (rankAtShape P S same v (fixedSort P S same v p)))
      ((regluedAtShape same A law U tests).hom.app ((Quotient.functor S.NamedRelation).obj v))
      (independentFixedPin same (A.regluedDiagram law U tests) (A.regluedDiagram_relations law U tests) v p) =
        independentFixedPin same A law v p := by
  cases same
  rcases p with ⟨⟨b, atVertex⟩, s⟩
  subst v
  let F := (freeRankIso T.left (P.fixedRanks b s).symm).hom
  let G := (originalFixedFrame (P := P) (T := T) b s).hom
  refine column A law U tests (P.fixedVertex b) ((P.fixedNames b).val.onSort s)
    (F ≫ G ≫ (((A.regluedDiagram law U tests).fixedMark b).onSort s).hom)
    (F ≫ G ≫ ((A.fixedMark b).onSort s).hom) ?_
  rw [Category.assoc, Category.assoc, A.regluedDiagram_fixedColumn law U tests b s]

/-- For the marked comparisons of Theorem 8.6 this step uses
the given global parameter as a map from the free line from Definition 8.5. -/
theorem regluedAtShape_parameter (v : S.Vertex) (p : ParameterNames P S same v) :
    map (Marked.freeModuleSheaf T.left 1)
      ((regluedAtShape same A law U tests).hom.app ((Quotient.functor S.NamedRelation).obj v))
      (independentParameterPin same (A.regluedDiagram law U tests) (A.regluedDiagram_relations law U tests) v p) =
        independentParameterPin same A law v p := by
  cases same
  rcases p with ⟨p, atVertex⟩
  subst v
  exact column A law U tests (P.parameterVertex p) (P.parameterSort p) _ _
    (A.regluedDiagram_parameter law U tests p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
