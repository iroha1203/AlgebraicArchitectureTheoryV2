import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelPullback
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelSelection
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainSelectionPullback

/-! # The mixed square for local models with prescribed Laws

## Implementation notes

The square on native models uses the restriction of the comparison on the
expanded signature. The two paths on local models are identified after
assembly. Full faithfulness gives the unique local comparison, and the
last equation verifies that it recovers the specified native square.
-/

noncomputable section
universe u v w

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded expandedNames)
open SHIGURE.Reconstruction.TensorDomains.Inclusions (rename)

open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)

variable {σ τ : Signature.{u}} {k : Type u} [CommRing k] {I : Type v} {J : Type w}
  {P : AffineLawPresentation k (expanded τ)} {Q : AffineLawPresentation k (expanded σ)}
  {K : J → DomainLaws.Clause τ} {L : I → DomainLaws.Clause σ}
  (n : SignatureNames σ τ) (r : LawPresentationRestriction (expandedNames n) Q P)
  (h : ∀ i, ∃ j, K j = rename n (L i))
  {X Y : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) [Flat f]

/-- Assembly keeps every morphism after imposing both kinds of Law. -/
def modelFullyFaithful (P : AffineLawPresentation k (expanded σ)) (L : I → DomainLaws.Clause σ) :
    (modelAssembly P L b).FullyFaithful :=
  ReadingFunctor.restrictFullyFaithful (A := assembly X σ)
    (P := conditions P L b) (Q := DomainLaws.laws P L b) (conditions_iff P L b)
    (fullyFaithful X σ)

/-- Select the indicated Laws on either side of a flat change of scheme. -/
def realizationSelectPullback :
    realizationSelect n r h b ⋙ realizationPullback Q L b f ≅
      realizationPullback P K b f ⋙ realizationSelect n r h (f ≫ b) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ ((restrictionPullback n f).app M.obj))
    (fun m => ObjectProperty.hom_ext _ ((restrictionPullback n f).hom.naturality m.hom))

/-- Compare assembly after selection and then flat pullback. -/
def modelSelectThenPullAssembly :
    (modelSelect n r h b ⋙ modelPullback Q L b f) ⋙ modelAssembly Q L (f ≫ b) ≅
      modelAssembly P K b ⋙ realizationSelect n r h b ⋙ realizationPullback Q L b f :=
  isoWhiskerLeft (modelSelect n r h b) (modelComparison Q L b f) ≪≫
    isoWhiskerRight (eqToIso (modelSelect_squares n r h b).2) (realizationPullback Q L b f)

/-- Compare assembly after flat pullback and then selection. -/
def modelPullThenSelectAssembly :
    (modelPullback P K b f ⋙ modelSelect n r h (f ≫ b)) ⋙ modelAssembly Q L (f ≫ b) ≅
      modelAssembly P K b ⋙ realizationPullback P K b f ⋙ realizationSelect n r h (f ≫ b) :=
  isoWhiskerLeft (modelPullback P K b f) (eqToIso (modelSelect_squares n r h (f ≫ b)).2) ≪≫
    isoWhiskerRight (modelComparison P K b f) (realizationSelect n r h (f ≫ b))

/-- Theorem 22.2a(1) with the selected equations and inclusion clauses. -/
def modelSelectPullback :
    modelSelect n r h b ⋙ modelPullback Q L b f ≅
      modelPullback P K b f ⋙ modelSelect n r h (f ≫ b) :=
  ((modelFullyFaithful (f ≫ b) Q L).whiskeringRight (Models P K b)).preimageIso
    (modelSelectThenPullAssembly n r h b f ≪≫
      isoWhiskerLeft (modelAssembly P K b) (realizationSelectPullback n r h b f) ≪≫
        (modelPullThenSelectAssembly n r h b f).symm)

/-- Compatibility with the actual realization square, including every
morphism between the changed Law models. -/
theorem modelSelectPullback_assembly :
    isoWhiskerRight (modelSelectPullback n r h b f) (modelAssembly Q L (f ≫ b)) ≪≫
      modelPullThenSelectAssembly n r h b f =
    modelSelectThenPullAssembly n r h b f ≪≫
      isoWhiskerLeft (modelAssembly P K b) (realizationSelectPullback n r h b f) :=
  assembly_preimage (modelFullyFaithful (f ≫ b) Q L) (modelSelectThenPullAssembly n r h b f)
    (isoWhiskerLeft (modelAssembly P K b) (realizationSelectPullback n r h b f))
    (modelPullThenSelectAssembly n r h b f)

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
