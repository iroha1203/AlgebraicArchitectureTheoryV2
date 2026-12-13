import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedTotalCategory

/-! # All original vertical comparisons in the actual fixed Copying Arrow category -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)
  (data : SheafStructure K (Scheme.zariskiTopology.over R.unop))

/-- Read the forward map of a total endpoint isomorphism to turn the Theorem 7.6 shared condition
into the lifting criterion. -/
private theorem endpointFixes_ofIso_iff
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'} (e : A ≅ B) :
    EndpointFixesShared D names (TotalEndpointIso.ofIso e) ↔ FixedHorizontal D names e.hom := by
  have forward : (TotalEndpointIso.ofIso e).toHom = e.hom :=
    congrArg Iso.hom (TotalEndpointIso.toIso_ofIso e)
  change (SharedTheoryArrow D names e.hom.base ∧ FixesShared D names (TotalEndpointIso.ofIso e).toHom) ↔
    (SharedTheoryArrow D names e.hom.base ∧ FixesShared D names e.hom)
  rw [forward]

/-- The tested full comparison predicate is exactly fixedness of the two
original total vertical comparison legs of the actual Arrow isomorphism. -/
theorem allEndpointsFixShared_iff
    {A B A' B' : TotalCategory (D.copyingModels U R).toPseudoFunctor'}
    {f : A ⟶ B} {g : A' ⟶ B'} (e : Arrow.mk f ≅ Arrow.mk g) :
    AllEndpointsFixShared D names (TotalComparison.ofArrowIso e) ↔
      FixedHorizontal D names e.hom.left ∧ FixedHorizontal D names e.hom.right :=
  and_congr (endpointFixes_ofIso_iff D names (Comma.leftIso e))
    (endpointFixes_ofIso_iff D names (Comma.rightIso e))

/-- Forget the prescribed reducts on both ends of an arrow to identify the ambient squares to be
lifted in Theorem 7.6. -/
private abbrev forgetArrows := (FixedTotal.forget D names data).mapArrow

/-- When both forward endpoint maps preserve the shared data, lift their commuting square to a fixed
arrow isomorphism for Theorem 7.6. -/
private def liftArrowIso {A B : Arrow (FixedTotal D names data)}
    (e : (forgetArrows D names data).obj A ≅ (forgetArrows D names data).obj B)
    (left : FixedHorizontal D names e.hom.left) (right : FixedHorizontal D names e.hom.right) : A ≅ B :=
  Arrow.isoMk (FixedTotal.liftIso (A := A.left) (B := B.left) (Comma.leftIso e) left)
    (FixedTotal.liftIso (A := A.right) (B := B.right) (Comma.rightIso e) right) (by
      apply FixedTotal.hom_ext
      exact e.hom.w)

/-- Every isomorphism of actual fixed arrows is exactly an original native
Arrow isomorphism with the fixed predicate at both endpoints. -/
def fixedArrowIsoEquiv (A B : Arrow (FixedTotal D names data)) :
    (A ≅ B) ≃ {e : (forgetArrows D names data).obj A ≅ (forgetArrows D names data).obj B //
      AllEndpointsFixShared D names (TotalComparison.ofArrowIso e)} where
  toFun e := by
    let e' := (forgetArrows D names data).mapIso e
    exact ⟨e', (allEndpointsFixShared_iff D names e').2
      ⟨FixedTotal.fixed e.hom.left, FixedTotal.fixed e.hom.right⟩⟩
  invFun e :=
    let fixed := (allEndpointsFixShared_iff D names e.val).1 e.property
    liftArrowIso D names data e.val fixed.1 fixed.2
  left_inv e := by
    apply Iso.ext
    apply Arrow.hom_ext
    · apply FixedTotal.hom_ext
      rfl
    · apply FixedTotal.hom_ext
      rfl
  right_inv e := by
    apply Subtype.ext
    apply Iso.ext
    exact Arrow.hom_ext _ _ rfl rfl

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
