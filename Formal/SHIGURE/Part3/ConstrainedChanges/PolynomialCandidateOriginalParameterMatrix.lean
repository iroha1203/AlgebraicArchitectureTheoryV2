import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapRawFreeSquare

/-! # The original retained parameter as a column on the actual cover -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory SchemeDescent Opposite PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies PolynomialCandidatePointOverlap

/-- The original GL parameter equation includes the rectangular rank-one
column equation over the coefficient ring itself. -/
theorem WholeDiagramMatrixComparison.parameterColumn {k R : Type u}
    [CommRing k] [CommRing R] [Algebra k R] {P : PolynomialDiagramSpec k}
    {L K : SemanticDiagram P R} (c : WholeDiagramMatrixComparison L K) (p : P.Parameter) :
    (c.matrices (P.parameterVertex p)).matrices (P.parameterSort p) *
        Matrix.of (fun i (_ : Fin 1) => L.parameters p i) =
      Matrix.of (fun i (_ : Fin 1) => K.parameters p i) := by
  ext i j
  have h := congrFun (c.parameter p R) i
  rw [PolynomialBasisFamily.natural_app] at h
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply, Matrix.of_apply,
    PolynomialBasisFamily.matrices] using h

/-- Canonical rectangular free-frame pullback has the actual entrywise
coefficient-ring action, including rank-one column maps. -/
theorem canonicalFreePull_matrix {X Y : Scheme.{u}} (f : Y ⟶ X) (m n : ℕ)
    (H : Marked.freeModuleSheaf X m ⟶ Marked.freeModuleSheaf X n) :
    freeSheafLinearMapMatrixEquiv Y m n (canonicalFreePull f m n H) =
      (freeSheafLinearMapMatrixEquiv X m n H).map f.appTop.hom := by
  ext i j
  rw [Matrix.map_apply, freeSheafLinearMapMatrix_globalBasis, freeSheafLinearMapMatrix_globalBasis]
  exact RealizationFamilies.Quotient.freeSheafMapPullback_globalBasis f m n H i j

/-- Pullback of the absolute Γ–Spec unit induces the identity on its own
section algebra, rather than a new coefficient map. -/
theorem originalAffineTest_sectionMap {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (SHIGURE.specGlobalHom (f ≫ X.toSpecΓ)).hom = f.appTop.hom := by
  have unit : SHIGURE.specGlobalHom X.toSpecΓ = 𝟙 Γ(X, ⊤) := by
    apply (SHIGURE.specGlobalHom (X := X) (B := Γ(X, ⊤))).symm.injective
    rw [Equiv.symm_apply_apply]
    change X.toSpecΓ = (ΓSpec.adjunction.homEquiv X (Opposite.op Γ(X, ⊤))) (𝟙 Γ(X, ⊤)).op
    rw [Adjunction.homEquiv_apply]
    change X.toSpecΓ = ΓSpec.adjunction.unit.app X ≫ Scheme.Spec.map (𝟙 (Opposite.op Γ(X, ⊤)))
    rw [show Scheme.Spec.map (𝟙 (Opposite.op Γ(X, ⊤))) = 𝟙 _ from Scheme.Spec.map_id _]
    exact (Category.comp_id (ΓSpec.adjunction.unit.app X)).symm
  have h : SHIGURE.specGlobalHom (f ≫ X.toSpecΓ) = Scheme.Γ.map f.op :=
    (SHIGURE.specGlobalHom_precomp f X.toSpecΓ).trans
      ((congrArg (fun e => e ≫ Scheme.Γ.map f.op) unit).trans (Category.id_comp _))
  exact congrArg CommRingCat.Hom.hom h

namespace PolynomialCandidatePointPairwise.RawPairwiseGL

open PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover)

/-- The original rank-one sheaf map in the actual local vertex frame reads
its original chart parameter vector without changing the ambient vertex. -/
theorem parameter_framed_matrix (p : P.Parameter) (r : cover.I₀) :
    freeSheafLinearMapMatrixEquiv (cover.X r) 1 (P.rank (P.parameterVertex p) (P.parameterSort p))
      (D.parameter p r ≫ (D.frame r (P.parameterVertex p) (P.parameterSort p)).inv) =
      (fun j (_ : Fin 1) => (D.chartNativeData r).parameters p j : Matrix _ (Fin 1) _) := by
  let R := Γ(cover.X r, ⊤)
  let n := P.rank (P.parameterVertex p) (P.parameterSort p)
  let f := (cover.X r).toSpecΓ
  let D₀ := D.chartNativeData r
  let h := Realization.parameter D₀ p
  have normalized : D.parameter p r ≫ (D.frame r (P.parameterVertex p) (P.parameterSort p)).inv =
      canonicalFreePull f 1 n h := by
    simp only [RawPairwiseGL.parameter, RawPairwiseGL.frame, canonicalPulledFrame,
      Realization.frame, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.refl_inv,
      canonicalFreePull, Category.assoc, f, n, h, D₀, RawPairwiseGL.chartNativeData]
    have idMap := (Scheme.Modules.pullback f).map_id (Marked.freeModuleSheaf (Spec (.of R)) n)
    rw [idMap]
    exact congrArg (fun a => (freeModuleSheafPullbackIso f 1).inv ≫
      (Scheme.Modules.pullback f).map h ≫ a) (Category.id_comp (freeModuleSheafPullbackIso f n).hom)
  rw [normalized, canonicalFreePull_matrix]
  have entries : freeSheafLinearMapMatrixEquiv (Spec (.of R)) 1 n h =
      (fun j (_ : Fin 1) => (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm
        (D₀.parameters p j) : Matrix _ (Fin 1) _) :=
    (freeSheafLinearMapMatrixEquiv (Spec (.of R)) 1 n).apply_symm_apply _
  rw [entries]
  ext j i
  change (cover.X r).toSpecΓ.appTop.hom
    ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm (D₀.parameters p j)) =
      D₀.parameters p j
  rw [Scheme.toSpecΓ_appTop]
  exact (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.apply_symm_apply _

end PolynomialCandidatePointPairwise.RawPairwiseGL
end SHIGURE.ConstrainedChanges
