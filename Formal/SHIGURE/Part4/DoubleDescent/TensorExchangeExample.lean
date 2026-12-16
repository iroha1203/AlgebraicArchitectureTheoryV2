import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeValidity
import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsExample

/-! # Testing the partial domain only where it is named in Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorDomains.Example
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorMono.Example

/-- Keeping all slots reflects the validity tests. -/
private theorem reflect {τ : Signature.{0}} {S : Scheme.{0}} (A : Presentation S τ) :
    valid τ S ((retain (SignatureNames.identity τ) S).obj A) ↔ valid τ S A := by
  rw [valid_retain_iff, DomainCover.valid_iff]
  apply forall_congr'
  intro d
  have t : slotMap (SignatureNames.identity τ) d = d := by cases d <;> rfl
  rw [t]

/-- A retained partial constant detects the failed embedding and accepts
the original full domain. Both have the same ambient and original carriers. -/
theorem retained_contrast :
    let G := retain (SignatureNames.identity sig) (Spec (CommRingCat.of ℤ))
    valid sig _ (G.obj (candidate (𝟙 line))) ∧ ¬ valid sig _ (G.obj (candidate 0)) :=
  ⟨(reflect (candidate (𝟙 line))).mpr contrast.1, fun h => contrast.2 ((reflect (candidate 0)).mp h)⟩

/-- Retain just the nullary relation and the original sort. -/
private def smaller : Signature :=
  { sig with Partial := Empty, partialArity := Empty.elim }

/-- Restrict away the partial constant. -/
private def names : SignatureNames smaller sig where
  onSort := id
  onTotal := Empty.elim
  onRel := id
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity o := nomatch o
  relInputs _ := rfl
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Evaluate one slot without assuming anything about other slots. -/
private theorem operation_tests_of_frame_embed {τ : Signature.{0}} {S : Scheme.{0}} (A : Presentation S τ)
    (d : Slot τ) (h : IsIso (frame A d)) (k : Mono (embed A d)) :
    IsIso (A.obj.total (DomainCover.identify τ d)) ∧
      Mono (A.obj.total (DomainCover.includeDomain τ d)) := by
  unfold frame at h
  unfold embed at k
  rw [isIso_iff_mono_and_epi, mono_comp_iff_of_isIso, epi_comp_iff_of_epi,
    ← isIso_iff_mono_and_epi] at h
  rw [mono_comp_iff_of_isIso] at k
  exact ⟨h,k⟩

/-- The relation piece alone accepts the failed partial embedding,
since the omitted partial constant has the only defective inclusion. -/
theorem relation_piece :
    valid smaller _ ((retain names (Spec (CommRingCat.of ℤ))).obj (candidate 0)) := by
  apply (valid_retain_iff names (candidate 0)).mpr
  rintro (r | p)
  · apply operation_tests_of_frame_embed (candidate 0) (.inl r)
    · unfold candidate
      rw [present_frame]
      infer_instance
    · unfold candidate
      rw [present_embed]
      exact mono_contrast.1
  · exact nomatch p

end SHIGURE.TensorDomains.Example
