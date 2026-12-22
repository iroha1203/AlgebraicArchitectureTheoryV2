import Formal.SHIGURE.Part3.SemanticChanges.CoefficientDomainTheorySemantics
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainExtensionMaps

/-! # Typed changes of name and scalar extension of a single inclusion

## Implementation notes

Theorem 22.2a(1) permits a single flat coefficient map on arbitrary
submodules. Universal injectivity, used for Chapter 7's category over
all algebras, is stronger than needed here. We first show that the
linear equivalence reindexing the typed argument positions commutes
with scalar change. The resulting pointwise square compares both
the images and the values on those images. Retaining positions allows
two different occurrences to have identical sort names after reindexing.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure SemanticChanges.TensorTheory
open scoped TensorProduct

variable {k : Type u} [CommRing k] {σ τ : Signature.{u}}

section Ambient

variable {R : Type u} [CommRing R] [Algebra k R]
    {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : X ≃ₗ[k] Y) (D : Submodule k Y)

/-- The scalar tensor of the reindexed domain maps to the same point under
the two composites of the transported inclusion square. -/
private theorem subtype_point (z : R ⊗[k] D.comap e.toLinearMap) :
    D.subtype.baseChange R ((e.ofSubmodule' D).baseChange k R _ _ z) =
      e.toLinearMap.baseChange R ((D.comap e.toLinearMap).subtype.baseChange R z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor of a reindexed inclusion stays injective at the particular
algebra under consideration. -/
theorem comap_admits (h : (DomainTables.read D).Admits R) :
    (DomainTables.read (D.comap e.toLinearMap)).Admits R := by
  intro x y hxy
  apply ((e.ofSubmodule' D).baseChange k R _ _).injective
  apply h
  exact (subtype_point e D x).trans
    ((congrArg (e.toLinearMap.baseChange R) hxy).trans (subtype_point e D y).symm)

/-- Splitting is invariant under the reindexing needed for declaration restrictions. -/
theorem comap_split (h : (DomainTables.read D).Split) :
    (DomainTables.read (D.comap e.toLinearMap)).Split := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(e.ofSubmodule' D).symm.toLinearMap.comp (p.comp e.toLinearMap), ?_⟩
  apply LinearMap.ext
  intro x
  apply (e.ofSubmodule' D).injective
  change e.ofSubmodule' D ((e.ofSubmodule' D).symm (p (e x.val))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun hp (e.ofSubmodule' D x)

end Ambient

variable (R : Type u) [CommRing R] [Algebra k R]

/-- Transport of an output along an equality of sort names acts on an
extended carrier by tensoring the original transport. -/
theorem output_transport (A : TensorStructure k τ) {s t : τ.SortType} (h : s = t) :
    (eqToIso (congrArg (extendStructure k R A).carrier h)).hom.hom =
      (eqToIso (congrArg A.carrier h)).hom.hom.baseChange R := by
  cases h
  exact LinearMap.baseChange_id.symm

/-- The ordered input equivalence of the restricted declarations commutes
with scalar extension on the entire input tensor. -/
theorem input_square (A : TensorStructure k τ) (f : σ.SortType → τ.SortType)
    (Γ : List σ.SortType) (Δ : List τ.SortType) (h : Γ.map f = Δ) :
    (domainInputs (extendStructure k R A) f Γ Δ h).toLinearMap.comp
      (inputTensorBaseChange k (A.carrier ∘ f) R Γ).toLinearMap =
      (inputTensorBaseChange k A.carrier R Δ).toLinearMap.comp
        ((domainInputs A f Γ Δ h).toLinearMap.baseChange R) := by
  subst Δ
  apply domainChangedInput_ext (A.carrier ∘ f) Γ
  intro x
  let y (j : TensorPosition Γ) : (extendStructure k R A).carrier (f j.1) :=
    (1 : R) ⊗ₜ[k] x j
  change renamedArgumentsEquiv (extendStructure k R A) f Γ
      (inputTensorBaseChange k (A.carrier ∘ f) R Γ ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x)) =
    inputTensorBaseChange k A.carrier R (Γ.map f)
      ((renamedArgumentsEquiv A f Γ).toLinearMap.baseChange R ((1 : R) ⊗ₜ[k] PiTensorProduct.tprod k x))
  simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, inputTensorBaseChange_unit_tprod,
    renamedArgumentsEquiv_tprod]
  change renamedArgumentsEquiv (extendStructure k R A) f Γ (PiTensorProduct.tprod R y) = _
  rw [renamedArgumentsEquiv_tprod (S := σ) (extendStructure k R A) f Γ y]
  apply congrArg (PiTensorProduct.tprod R)
  funext j
  obtain ⟨a, rfl⟩ := (TensorPosition.mapEquiv f Γ).surjective j
  rw [renameArguments_apply_mapEquiv, renameArguments_apply_mapEquiv]
  exact DFunLike.congr_fun (output_transport R A
    (congrArg Sigma.fst (TensorPosition.mapEquiv_apply f Γ a)).symm) (y a)

variable (A : TensorStructure k τ) (f : σ.SortType → τ.SortType) (Γ : List σ.SortType)
    (Δ : List τ.SortType) (h : Γ.map f = Δ) (D : Submodule k (InputTensor k A.carrier Δ))

/-- Every changed tensor point of the selected submodule is the corresponding
point of the original one, with the ordered input equivalence applied. -/
theorem image_point (z : R ⊗[k] D.comap (domainInputs A f Γ Δ h).toLinearMap) :
    domainInputs (extendStructure k R A) f Γ Δ h
      (extendDomainMap (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ h).toLinearMap).subtype z) =
      extendDomainMap R D.subtype (((domainInputs A f Γ Δ h).ofSubmodule' D).baseChange k R _ _ z) := by
  let e := domainInputs A f Γ Δ h
  exact (DFunLike.congr_fun (input_square R A f Γ Δ h)
    ((D.comap e.toLinearMap).subtype.baseChange R z)).trans
      (congrArg (inputTensorBaseChange k A.carrier R Δ) (subtype_point e D z).symm)

/-- Membership of every tensor in the selected image is preserved and
reflected. Image equality itself requires no injectivity on the original domain. -/
theorem image_comap :
    extendedDomain (M := A.carrier ∘ f) R (D.comap (domainInputs A f Γ Δ h).toLinearMap).subtype =
      (extendedDomain R D.subtype).comap
        (domainInputs (extendStructure k R A) f Γ Δ h).toLinearMap := by
  let q := ((domainInputs A f Γ Δ h).ofSubmodule' D).baseChange k R _ _
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨q z, (image_point R A f Γ Δ h D z).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := q.surjective w
    exact ⟨z, (domainInputs (extendStructure k R A) f Γ Δ h).injective
      ((image_point R A f Γ Δ h D z).trans hw)⟩

end SHIGURE.Reconstruction.TensorDomains.Extension
