import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport

/-! # Coefficient change on the original vertex Laws and on their Hpoly syntax -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P) (f : R →ₐ[k] S)

/-- Scalar restriction preserves the independent test before passing to the chart. -/
theorem holds_map (D : SemanticDiagram P R) (h : L.Holds D) :
    L.Holds ((semanticDiagramCoefficientFunctor f).obj D) := by
  intro v i
  rw [semanticDiagramCoefficientFunctor_models]
  have e : f.toRingHom.comp (algebraMap k R) = algebraMap k S := RingHom.ext f.commutes
  have a := (D.models v).val.satisfiesLaw_baseChange (algebraMap k R) f.toRingHom
    (L.law v i).2.2 (h v i)
  rw [e] at a
  exact a

/-- The restriction of the original coefficient action keeps every simultaneous comparison. -/
def change : (L.models (R := R)).FullSubcategory ⥤ (L.models (R := S)).FullSubcategory where
  obj D := ⟨(semanticDiagramCoefficientFunctor f).obj D.obj, L.holds_map f D.obj D.property⟩
  map a := ObjectProperty.homMk ((semanticDiagramCoefficientFunctor f).map a.hom)
  map_id D := ObjectProperty.hom_ext _ ((semanticDiagramCoefficientFunctor f).map_id D.obj)
  map_comp a b := ObjectProperty.hom_ext _ ((semanticDiagramCoefficientFunctor f).map_comp a.hom b.hom)

/-- The compiled and original objects have the same models, edge maps and parameters. -/
theorem forget_change (D : SemanticDiagram L.compile R) :
    L.forget ((semanticDiagramCoefficientFunctor f).obj D) =
      (semanticDiagramCoefficientFunctor f).obj (L.forget D) := rfl

/-- On all independent arrows the square compares the same matrices, including shared entries. -/
theorem comparison_change {D E : SemanticDiagram L.compile R} (a : D ⟶ E) :
    L.comparison ((semanticDiagramCoefficientFunctor f).map a) =
      (semanticDiagramCoefficientFunctor f).map (L.comparison a) := by
  apply WholeDiagramComparison.matrices_injective
  funext v
  rw [L.comparison_matrices, semanticDiagramCoefficientFunctor_map_matrices,
    semanticDiagramCoefficientFunctor_map_matrices, L.comparison_matrices]
  rfl

/-- The actual coefficient square, before quotienting by isomorphism classes. -/
def readChange :
    L.read ⋙ L.change f ≅ semanticDiagramCoefficientFunctor f ⋙ L.read :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro D E a
    change (L.read ⋙ L.change f).map a ≫ 𝟙 _ =
      𝟙 _ ≫ (semanticDiagramCoefficientFunctor f ⋙ L.read).map a
    rw [Category.comp_id, Category.id_comp]
    exact ObjectProperty.hom_ext _ (L.comparison_change f a).symm)

/-- Naturality of Theorem 8.6 for the whole arithmetic syntax and the independent
vertex Laws. Neither flatness nor reflection of vanishing is assumed. -/
def evaluationChange :
    (L.evaluation (R := R)).functor ⋙ L.change f ≅
      wholeDiagramSyntaxCoefficientTransport (P := L.compile) f ⋙ (L.evaluation (R := S)).functor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (L.readChange f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (wholeDiagramNativeCoefficientEvaluationIso (P := L.compile) f) _ ≪≫
    Functor.associator _ _ _

end SHIGURE.ConstrainedChanges.DiagramLaws
