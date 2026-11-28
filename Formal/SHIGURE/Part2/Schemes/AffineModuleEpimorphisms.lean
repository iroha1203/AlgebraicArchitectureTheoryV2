import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! # Epimorphisms and actual affine module sections

Quasi-coherence turns sheaf epimorphisms into surjections on affine
sections. The finite free source has its actual associated-sheaf
presentation, so applications to markings require no section-exactness
certificate. These APIs support Definition 6.3 and Lemma 23.8.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
universe u
variable {X : Scheme.{u}}

/-- The original named finite free sheaf is quasi-coherent on every
scheme. Its affine presentation uses the canonical free pullback
comparison and the associated sheaf of the standard coefficient module. -/
theorem freeModuleSheaf_quasiCoherent (X : Scheme.{u}) (m : ℕ) :
    IsQuasiCoherentModule
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) := by
  intro U
  refine ⟨ModuleCat.of Γ(X, U.1) (Fin m → Γ(X, U.1)), ⟨?_⟩⟩
  exact (freeModuleSheafAffineIso Γ(X, U.1) m).symm ≪≫
    (freeModuleSheafPullbackIso U.property.fromSpec m).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app _).symm

/-- A quasi-coherent sheaf epimorphism is surjective on each actual
affine section module. Both tilde presentations come from quasi-coherence. -/
theorem affineSections_surjective_of_epi {M N : X.Modules} (f : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) [Epi f]
    (U : X.affineOpens) : Function.Surjective ((f.val.app (op U.1)).hom) := by
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  let T := tilde.functor Γ(X, U.1)
  let f' := F.map f
  letI : IsIso ((F.obj M).fromTildeΓ) := isIso_fromTildeΓ_iff.mpr (hM U)
  letI : IsIso ((F.obj N).fromTildeΓ) := isIso_fromTildeΓ_iff.mpr (hN U)
  letI : Epi f' := F.map_epi f
  have comm : T.map (G.map f') ≫ (F.obj N).fromTildeΓ =
      (F.obj M).fromTildeΓ ≫ f' := Scheme.Modules.fromTildeΓNatTrans.naturality f'
  have hc : Epi (T.map (G.map f') ≫ (F.obj N).fromTildeΓ) := by
    rw [comm]
    infer_instance
  letI := hc
  letI : Epi (T.map (G.map f')) :=
    (epi_comp_iff_of_isIso _ (F.obj N).fromTildeΓ).mp hc
  letI : Epi (G.map f') := T.epi_of_epi_map inferInstance
  have comparison : f.val.app (op U.1) =
      (affineModuleSectionsIso U.property M).inv ≫ G.map f' ≫
        (affineModuleSectionsIso U.property N).hom := by
    rw [affineModuleSectionsIso_naturality]
    simp only [Iso.inv_hom_id_assoc]
  apply (ModuleCat.epi_iff_surjective _).mp
  rw [comparison]
  infer_instance

end
end SHIGURE.SchemeDescent
