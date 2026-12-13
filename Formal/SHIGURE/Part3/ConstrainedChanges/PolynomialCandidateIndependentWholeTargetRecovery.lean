import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeTargetPath
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalComparisons

/-! # The same canonical counit on the reindexed original Execution -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (B : IndependentMarkedDiagram Q T)
    (cover : FppfCover.{u,v} T.left) (law : B.OriginalRelations)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)

/-- The original named relation condition for the target shape, stated on
the independent actual target generator action. -/
abbrev OriginalRestrictedRelations : Prop :=
  P.shape.RespectsRelations (Paths.lift (ρ ⋙q B.originalEdges))

/-- Use naturality of a path isomorphism to transfer the reindexed target relations required by
Definition 8.5. -/
private theorem reflectsNamedRelations {C : Type*} [Category C]
    (S : FiniteDiagramPresentation) {F G : Paths S.Vertex ⥤ C}
    (c : F ≅ G) (h : S.RespectsRelations G) : S.RespectsRelations F := by
  intro r
  apply (cancel_mono (c.hom.app (S.target r))).1
  exact (c.hom.naturality (S.left r)).trans
    ((congrArg (fun u => c.hom.app (S.source r) ≫ u) (h r)).trans
      (c.hom.naturality (S.right r)).symm)

/-- Relation preservation of the actual original reindexed path action
implies relation preservation of the effective atlas action. -/
theorem actualRestrictedTargetRelations (h : OriginalRestrictedRelations B ρ) :
    P.shape.RespectsRelations
      (Paths.lift (ρ ⋙q (B.actualHomAtlas cover).descendedEdges (B.actualHomAtlas_laws cover law))) :=
  reflectsNamedRelations P.shape (actualRestrictedPathsIso B cover law ρ) h

/-- The original independently given target action on the source
Execution, with no presentation-dependent affinity input. -/
noncomputable def originalRestrictedExecution (h : OriginalRestrictedRelations B ρ) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics T.left) :=
  P.shape.descend (Paths.lift (ρ ⋙q B.originalEdges)) h

/-- The recovered whole target in the existing local-to-global Hom theorem
is exactly the independent reindexed original Execution through its named
C2 model counits. -/
noncomputable def actualRestrictedExecutionIso (h : OriginalRestrictedRelations B ρ) :
    P.shape.descend
      (Paths.lift (ρ ⋙q (B.actualHomAtlas cover).descendedEdges (B.actualHomAtlas_laws cover law)))
      (actualRestrictedTargetRelations B cover law ρ h) ≅ originalRestrictedExecution B ρ h :=
  Quotient.natIsoLift P.shape.NamedRelation (actualRestrictedPathsIso B cover law ρ)

/-- The restricted target counit acts by identity on each original theory. -/
theorem actualRestrictedExecutionIso_base_hom (h : OriginalRestrictedRelations B ρ) (z : P.shape.Vertex) :
    ((actualRestrictedExecutionIso B cover law ρ h).hom.app
      ((Quotient.functor P.shape.NamedRelation).obj z)).base = 𝟙 _ := by
  change ((actualRestrictedPathsIso B cover law ρ).app z).hom.base = 𝟙 _
  have base : (B.actualHomAtlas_vertexIso cover (ρ.obj z)).hom.base = 𝟙 _ := rfl
  simpa only [actualRestrictedPathsIso_app B cover law ρ z] using base

/-- The same literal original theories are read in the inverse counit. -/
theorem actualRestrictedExecutionIso_base_inv (h : OriginalRestrictedRelations B ρ) (z : P.shape.Vertex) :
    ((actualRestrictedExecutionIso B cover law ρ h).inv.app
      ((Quotient.functor P.shape.NamedRelation).obj z)).base = 𝟙 _ := by
  change ((actualRestrictedPathsIso B cover law ρ).app z).inv.base = 𝟙 _
  have base : (B.actualHomAtlas_vertexIso cover (ρ.obj z)).inv.base = 𝟙 _ := rfl
  simpa only [actualRestrictedPathsIso_app B cover law ρ z] using base

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
