import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffineChange
import Formal.SHIGURE.Part2.Families.DeclarationLawRestriction
import Formal.SHIGURE.Part3.SemanticChanges.OriginalSupportReflection

/-! # Retained Laws, ranks and scalar extension of tensor graphs (Theorem 22.2a)

## Implementation notes

Use the typed declaration data of the scheme restriction even on an
affine test. In particular the retained polynomial equation is compared
with its ordered inputs and output. No part of the restriction requires
a proof of preservation on semantic models as input. Factoring through
typed substitution gives the coefficient square on the entire category.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory RealizationFamilies TensorRealization SemanticChanges.TensorTheory

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    {σ τ : Signature.{u}} {n : SignatureNames σ τ}
    {Q : AffineLawPresentation k σ} {P : AffineLawPresentation k τ}
    (r : LawPresentationRestriction n Q P) (rank : τ.SortType → ℕ) (c : k →+* R)

/-- The meaning of polynomial text depends on its typed expression alone. -/
private theorem holds_iff_of_syntax_eq {Γ Δ : List τ.SortType} {s t : τ.SortType}
    {p : PolynomialLaw k τ Γ s} {q : PolynomialLaw k τ Δ t}
    (hp : (⟨Γ, s, p⟩ : Σ L, Σ j, PolynomialLaw k τ L j) = ⟨Δ, t, q⟩)
    (X : TensorStructure R τ) : p.Holds c X ↔ q.Holds c X := by
  cases hp
  rfl

include r in
/-- Restriction retains both kinds of equations and exactly the declared ranks. -/
theorem restrict_affineProperty (X : TensorStructure R τ) (h : affineProperty P rank c X) :
    affineProperty Q (rank ∘ n.onSort) c (X.restrict n) := by
  refine ⟨fun s => h.1 (n.onSort s), fun s => h.2.1 (n.onSort s), ?_, ?_⟩
  · intro i
    have law := h.2.2.1 (r.tensorIndex i)
    rw [r.tensorSyntax i, ← TensorLaw.rename_mapScalars] at law
    exact (TensorLaw.holds_rename_iff n _ X).mp law
  · intro i
    have law := (holds_iff_of_syntax_eq c (r.polynomialSyntax i) X).mp
      (h.2.2.2 (r.polynomialIndex i))
    exact (PolynomialLaw.Holds_rename_iff n (Q.polynomialLaw i) c X).mp law

/-- Direct restriction in the full category of affine realizations. -/
def affineReduct : AffineRealization P rank c ⥤ AffineRealization Q (rank ∘ n.onSort) c :=
  (affineProperty Q (rank ∘ n.onSort) c).lift
    ((affineProperty P rank c).ι ⋙ pullback (Substitution.ofNames n))
    (by
      intro X
      change affineProperty Q _ c (structurePullback (Substitution.ofNames n) X.obj)
      rw [structurePullback_ofNames]
      exact restrict_affineProperty r rank c X.obj X.property)

/-- Coefficient change commutes with restriction on every realization and every arrow. -/
theorem affineReduct_change [Algebra R S] :
    affineReduct r rank c ⋙ affineBaseChange (S := S) Q (rank ∘ n.onSort) c =
      affineBaseChange (S := S) P rank c ⋙ affineReduct r rank ((algebraMap R S).comp c) := by
  apply Specified.RawCompletion.supportFunctor_ext
  change (affineProperty P rank c).ι ⋙ (pullback (Substitution.ofNames n) ⋙
    extendStructureFunctor R S σ) =
    (affineProperty P rank c).ι ⋙ (extendStructureFunctor R S τ ⋙ pullback (Substitution.ofNames n))
  rw [coefficient_square, mapScalars_names]

/-- The local functor discards precisely the omitted declarations. -/
def affineRestrict : Affine P rank c ⥤ Affine Q (rank ∘ n.onSort) c :=
  ReadingTransport.transport (affineIso P rank c) (affineIso Q (rank ∘ n.onSort) c)
    (affineReduct r rank c)

/-- On objects the restriction is given by selecting the actual operations and quantities. -/
theorem affineRestrict_obj (X : Affine P rank c) :
    ((affineRestrict r rank c).obj X).obj = Object.read (X.obj.assemble.restrict n) := by
  change Object.read (structurePullback (Substitution.ofNames n) X.obj.assemble) = _
  rw [structurePullback_ofNames]

/-- Restricting a reading retains the comparison graphs on the selected sorts. -/
theorem affineRestrict_reading :
    (affineIso P rank c).hom.toFunctor ⋙ affineRestrict r rank c =
      affineReduct r rank c ⋙ (affineIso Q (rank ∘ n.onSort) c).hom.toFunctor :=
  ReadingTransport.reading (affineIso P rank c) (affineIso Q _ c) _

/-- Assembly gives the actual restriction of each affine model and map. -/
theorem affineRestrict_assembly :
    affineRestrict r rank c ⋙ (affineIso Q (rank ∘ n.onSort) c).inv.toFunctor =
      (affineIso P rank c).inv.toFunctor ⋙ affineReduct r rank c :=
  ReadingTransport.assembly (affineIso P rank c) (affineIso Q _ c) _

/-- The two orders of selection and scalar extension agree on local tables. -/
theorem affineRestrict_change [Algebra R S] :
    affineRestrict r rank c ⋙ affineChange (S := S) Q (rank ∘ n.onSort) c =
      affineChange (S := S) P rank c ⋙ affineRestrict r rank ((algebraMap R S).comp c) :=
  ReadingTransport.transport_square (affineIso P rank c) (affineIso Q (rank ∘ n.onSort) c)
    (affineIso Q (rank ∘ n.onSort) ((algebraMap R S).comp c))
    (affineIso P rank ((algebraMap R S).comp c)) (affineReduct_change (S := S) r rank c)

end SHIGURE.Reconstruction.TensorGraphs
