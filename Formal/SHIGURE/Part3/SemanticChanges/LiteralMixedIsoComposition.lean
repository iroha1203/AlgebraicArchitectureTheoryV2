import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedIsoPairEquivalence

/-! # Identities, inverses and composition for every assembled comparison

Theorem 7.6 respects all groupoid operations. These laws apply to arbitrary
actual comma isomorphisms and retain both original endpoint isomorphisms.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Assembly API carries the actual comma identity to the original mixed identity. -/
theorem assembleCommaIso_refl (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    assembleCommaIso f D (Iso.refl ((comparisonFunctor f D).obj C)) = Iso.refl C := by
  apply Iso.ext
  apply comparisonFunctor_map_injective f D
  change (comparisonFunctor f D).map (assembleCommaHom f D (𝟙 _)) =
    (comparisonFunctor f D).map (𝟙 C)
  rw [comparisonFunctor_map_assembleCommaHom, Functor.map_id]

/-- Assembly API respects inversion of every independently supplied comma isomorphism. -/
theorem assembleCommaIso_symm (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C') :
    assembleCommaIso f D e.symm = (assembleCommaIso f D e).symm := by
  apply Iso.ext
  rfl

/-- Assembly API respects composition for all actual comma isomorphisms. -/
theorem assembleCommaIso_trans (f : P ⟶ Q) (D : Structure K)
    {C C' C'' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C')
    (e' : (comparisonFunctor f D).obj C' ≅ (comparisonFunctor f D).obj C'') :
    assembleCommaIso f D (e ≪≫ e') = assembleCommaIso f D e ≪≫ assembleCommaIso f D e' := by
  apply Iso.ext
  apply comparisonFunctor_map_injective f D
  change (comparisonFunctor f D).map (assembleCommaHom f D (e.hom ≫ e'.hom)) =
    (comparisonFunctor f D).map (assembleCommaHom f D e.hom ≫ assembleCommaHom f D e'.hom)
  rw [Functor.map_comp, comparisonFunctor_map_assembleCommaHom,
    comparisonFunctor_map_assembleCommaHom, comparisonFunctor_map_assembleCommaHom]

/-- Whole pair API reads the two original identity isomorphisms from every mixed identity. -/
theorem readEndpointIsoPair_refl (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readEndpointIsoPair f D (Iso.refl C)).val =
      (Iso.refl (readSource f D C), Iso.refl (readTarget f D C)) :=
  Prod.ext (readSourceIso_refl f D C) (readTargetIso_refl f D C)

/-- Whole pair API inverts both original endpoint isomorphisms of any actual mixed comparison. -/
theorem readEndpointIsoPair_symm (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (e : C ≅ C') :
    (readEndpointIsoPair f D e.symm).val =
      ((readEndpointIsoPair f D e).val.1.symm, (readEndpointIsoPair f D e).val.2.symm) :=
  Prod.ext (readSourceIso_symm f D e) (readTargetIso_symm f D e)

/-- Whole pair API composes both independent original endpoint isomorphisms in their original order. -/
theorem readEndpointIsoPair_trans (f : P ⟶ Q) (D : Structure K)
    {C C' C'' : ComparisonFixedModel f D} (e : C ≅ C') (e' : C' ≅ C'') :
    (readEndpointIsoPair f D (e ≪≫ e')).val =
      ((readEndpointIsoPair f D e).val.1 ≪≫ (readEndpointIsoPair f D e').val.1,
       (readEndpointIsoPair f D e).val.2 ≪≫ (readEndpointIsoPair f D e').val.2) :=
  Prod.ext (readSourceIso_trans f D e e') (readTargetIso_trans f D e e')

/-- Arbitrary assembled comma identities retain both original endpoint identities. -/
theorem readEndpointIsoPair_assemble_refl (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) :
    (readEndpointIsoPair f D (assembleCommaIso f D
      (Iso.refl ((comparisonFunctor f D).obj C)))).val =
      (Iso.refl (readSource f D C), Iso.refl (readTarget f D C)) := by
  rw [assembleCommaIso_refl]
  exact readEndpointIsoPair_refl f D C

/-- Any assembled inverse retains the inverse of each whole original endpoint isomorphism. -/
theorem readEndpointIsoPair_assemble_symm (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C') :
    (readEndpointIsoPair f D (assembleCommaIso f D e.symm)).val =
      ((Comma.leftIso e).symm, (Comma.rightIso e).symm) := by
  rw [assembleCommaIso_symm, readEndpointIsoPair_symm]
  change ((readSourceIso f D (assembleCommaIso f D e)).symm,
    (readTargetIso f D (assembleCommaIso f D e)).symm) = _
  rw [readSourceIso_assembleCommaIso, readTargetIso_assembleCommaIso]

/-- Composition of any two comma comparisons retains both whole endpoint compositions. -/
theorem readEndpointIsoPair_assemble_trans (f : P ⟶ Q) (D : Structure K)
    {C C' C'' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C')
    (e' : (comparisonFunctor f D).obj C' ≅ (comparisonFunctor f D).obj C'') :
    (readEndpointIsoPair f D (assembleCommaIso f D (e ≪≫ e'))).val =
      (Comma.leftIso e ≪≫ Comma.leftIso e', Comma.rightIso e ≪≫ Comma.rightIso e') := by
  rw [assembleCommaIso_trans, readEndpointIsoPair_trans]
  change (readSourceIso f D (assembleCommaIso f D e) ≪≫
    readSourceIso f D (assembleCommaIso f D e'),
    readTargetIso f D (assembleCommaIso f D e) ≪≫
    readTargetIso f D (assembleCommaIso f D e')) = _
  rw [readSourceIso_assembleCommaIso, readSourceIso_assembleCommaIso,
    readTargetIso_assembleCommaIso, readTargetIso_assembleCommaIso]

end SHIGURE.SemanticChanges.LiteralMixed
