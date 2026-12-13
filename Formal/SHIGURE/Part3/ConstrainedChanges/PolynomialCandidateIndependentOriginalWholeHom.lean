import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeExecutionRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeTargetRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeHomDescent

/-! # All original whole Hom after transporting the two actual atlas counits -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}
    (A : IndependentMarkedDiagram P T) (B : IndependentMarkedDiagram Q T)
    (cover : FppfCover.{u,v} T.left)
    (la : A.OriginalRelations) (lb : B.OriginalRelations)
    (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (h : OriginalRestrictedRelations B ρ)
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory (ρ.obj z))

/-- The same whole-comparison fiber on the independently specified
original executions, with the original theory isomorphisms. -/
abbrev IndependentOriginalWholeHom :=
  {c : A.originalExecution la ≅ originalRestrictedExecution B ρ h //
    ∀ z : P.shape.Vertex, (TotalEndpointIso.ofIso
      (c.app ((Quotient.functor P.shape.NamedRelation).obj z))).theoryIso = ObjectProperty.isoMk _ (α z)}

/-- Fix the atlas comparisons over a common cover and the prescribed vertex theories for transport
along both counits in Theorem 8.6. -/
private abbrev AtlasWhole :=
  PolynomialCandidateGlobalHom.Whole (A.actualHomAtlas cover) (B.actualHomAtlas cover)
    ρ (A.actualHomAtlas_laws cover la) (B.actualHomAtlas_laws cover lb)
    (actualRestrictedTargetRelations B cover lb ρ h) α

/-- Conjugation by the same actual C2 counits transfers the entire whole
Hom equivalence to the independent originals. Identity theory components
of both counits preserve the chosen theory isomorphism fiber. -/
noncomputable def independentOriginalWholeHomTransport :
    AtlasWhole A B cover la lb ρ h α ≃ IndependentOriginalWholeHom A B la ρ h α where
  toFun f := by
    let c := A.actualHomAtlas_executionIso cover la
    let e := actualRestrictedExecutionIso B cover lb ρ h
    refine ⟨c.symm ≪≫ f.val ≪≫ e, ?_⟩
    intro z
    apply Iso.ext
    have theory := congrArg Iso.hom (f.property z)
    simp only [TotalEndpointIso.ofIso_theoryIso_hom, NatIso.trans_app, Iso.trans_hom,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    let j := (Quotient.functor P.shape.NamedRelation).obj z
    change (c.inv.app j).base ≫ (f.val.hom.app j).base ≫ (e.hom.app j).base =
      (ObjectProperty.isoMk _ (α z)).hom
    calc
      _ = 𝟙 _ ≫ (f.val.hom.app j).base ≫ 𝟙 _ :=
        congrArg₂ (fun a b => a ≫ (f.val.hom.app j).base ≫ b)
          (A.actualHomAtlas_executionIso_base_inv cover la z)
          (actualRestrictedExecutionIso_base_hom B cover lb ρ h z)
      _ = _ := by
        simpa only [Category.id_comp, Category.comp_id, TotalEndpointIso.ofIso_theoryIso_hom] using theory
  invFun f := by
    let c := A.actualHomAtlas_executionIso cover la
    let e := actualRestrictedExecutionIso B cover lb ρ h
    refine ⟨c ≪≫ f.val ≪≫ e.symm, ?_⟩
    intro z
    apply Iso.ext
    have theory := congrArg Iso.hom (f.property z)
    simp only [TotalEndpointIso.ofIso_theoryIso_hom, NatIso.trans_app, Iso.trans_hom,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    let j := (Quotient.functor P.shape.NamedRelation).obj z
    change (c.hom.app j).base ≫ (f.val.hom.app j).base ≫ (e.inv.app j).base =
      (ObjectProperty.isoMk _ (α z)).hom
    calc
      _ = 𝟙 _ ≫ (f.val.hom.app j).base ≫ 𝟙 _ :=
        congrArg₂ (fun a b => a ≫ (f.val.hom.app j).base ≫ b)
          (A.actualHomAtlas_executionIso_base_hom cover la z)
          (actualRestrictedExecutionIso_base_inv B cover lb ρ h z)
      _ = _ := by
        simpa only [Category.id_comp, Category.comp_id, TotalEndpointIso.ofIso_theoryIso_hom] using theory
  left_inv f := by
    apply Subtype.ext
    let c := A.actualHomAtlas_executionIso cover la
    let e := actualRestrictedExecutionIso B cover lb ρ h
    change c ≪≫ (c.symm ≪≫ f.val ≪≫ e) ≪≫ e.symm = f.val
    simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
  right_inv f := by
    apply Subtype.ext
    let c := A.actualHomAtlas_executionIso cover la
    let e := actualRestrictedExecutionIso B cover lb ρ h
    change c.symm ≪≫ (c ≪≫ f.val ≪≫ e.symm) ≪≫ e = f.val
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]

variable (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)))

/-- Existing effective whole-Hom descent, followed by the original
canonical comparisons, classifies all actual comparisons of the two
independent original executions in the given original theory fiber. -/
noncomputable def independentOriginalWholeHomEquiv :=
  (independentWholeHomAtlasEquiv A B cover la lb ρ
    (actualRestrictedTargetRelations B cover lb ρ h) a α ha q).trans
    (independentOriginalWholeHomTransport A B cover la lb ρ h α)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
