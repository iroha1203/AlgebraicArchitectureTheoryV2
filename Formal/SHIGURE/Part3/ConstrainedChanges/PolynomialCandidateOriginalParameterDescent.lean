import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterPackage

/-! # Recovery and uniqueness of the original descended parameter -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies

/-- Cancel the free line and vertex isomorphisms in the pullback formula to recover the Theorem 8.6
parameter. -/
private theorem parameterRecovery {C : Type*} [Category* C]
    {A B A' B' : C} (a : A ≅ A') (b : B ≅ B') (H : A ⟶ B) (m : A' ⟶ B')
    (read : H = a.hom ≫ m ≫ b.inv) : a.inv ≫ H ≫ b.hom = m := by
  rw [read]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (p : P.Parameter)

local notation "w" => P.parameterVertex p
local notation "s" => P.parameterSort p
local notation "M" => Marked.freeModuleSheaf T.left 1
local notation "N" => descendedParameterCarrier D p

/-- The generated vertex counit and the standard source line comparison
recover the original retained parameter of Definition 8.5 on every cover
member. This is the retained-parameter part of the local-object recovery
in Theorem 8.6. -/
theorem originalDescendedParameter_recovers (r : cover.I₀) :
    (freeModuleSheafPullbackIso (cover.f r) 1).inv ≫
        (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p) ≫
        (parameterVertexCounit D p r).hom = D.parameter p r := by
  let a := freeModuleSheafPullbackIso (cover.f r) 1
  let b := D.parameterVertexCounit p r
  let H := (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p)
  have read : H = a.hom ≫ D.parameter p r ≫ b.inv :=
    D.originalDescendedParameter_pullback p r
  change a.inv ≫ H ≫ b.hom = D.parameter p r
  exact parameterRecovery a b H (D.parameter p r) read

/-- The original local parameters determine the global parameter uniquely
on the same descended vertex. -/
theorem originalDescendedParameter_unique (H : M ⟶ N)
    (recovers : ∀ r : cover.I₀,
      (freeModuleSheafPullbackIso (cover.f r) 1).inv ≫
          (Scheme.Modules.pullback (cover.f r)).map H ≫
          (parameterVertexCounit D p r).hom = D.parameter p r) :
    H = D.originalDescendedParameter p := by
  apply quasiCoherentMap_eq_of_fppf cover (freeModuleSheaf_quasiCoherent T.left 1)
    ((D.globalModel w).carrierRank s).1.quasiCoherent
  intro r
  apply (cancel_epi (freeModuleSheafPullbackIso (cover.f r) 1).inv).1
  apply (cancel_mono (parameterVertexCounit D p r).hom).1
  simpa only [Category.assoc] using
    (recovers r).trans (D.originalDescendedParameter_recovers p r).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
