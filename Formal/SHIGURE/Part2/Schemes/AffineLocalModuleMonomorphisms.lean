import Formal.SHIGURE.Part2.Schemes.AffineModuleMonomorphisms
import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Native monomorphisms detected on the affine charts

Monicity in each actual affine quasi-coherent pullback implies monicity of
the original map of module sheaves. Affine pullback is compared with open
restriction, then the actual affine section maps detect cancellation on
the affine basis. No preservation of arbitrary monomorphisms by pullback
is assumed.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
universe u

/-- A natural isomorphism transfers monicity of one particular mapped arrow. -/
private theorem mono_map_of_natIso {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {M N : C} (f : M ⟶ N) [Mono (G.map f)] :
    Mono (F.map f) := by
  have h : F.map f = e.hom.app M ≫ G.map f ≫ e.inv.app N := by
    rw [← Category.assoc, ← e.hom.naturality f, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  rw [h]
  infer_instance

/-- Injectivity on the actual affine section modules forces cancellation of native sheaf maps. -/
private theorem module_mono_of_affine_sections {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N)
    (injective : ∀ U : X.affineOpens, Function.Injective (f.val.app (op U.1))) :
    Mono f := by
  constructor
  intro P a b h
  apply (Scheme.Modules.toPresheaf X).map_injective
  have hb : TopologicalSpace.Opens.IsBasis
      (Set.range (fun U : X.affineOpens => U.1)) := by
    simpa only [Subtype.range_coe_subtype] using X.isBasis_affineOpens
  apply TopCat.Sheaf.hom_ext P.presheaf ⟨M.presheaf, M.isSheaf⟩ hb
  intro U
  ext x
  apply injective U
  exact congrArg (fun m => m.val.app (op U.1) x) h

/-- A monic actual affine pullback gives an injective original section map on that affine open. -/
private theorem affine_sections_injective_of_pullback_mono {X : Scheme.{u}}
    {M N : X.Modules} (f : M ⟶ N) (U : X.affineOpens)
    [Mono ((pullback U.property.fromSpec).map f)] :
    Function.Injective (f.val.app (op U.1)) := by
  let F := restrictFunctor U.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U.1))
  haveI : Mono (F.map f) := mono_map_of_natIso
    (restrictFunctorIsoPullback U.property.fromSpec) f
  letI : G.IsRightAdjoint := (tilde.adjunction (R := Γ(X, U.1))).isRightAdjoint
  have comparison : f.val.app (op U.1) =
      (affineModuleSectionsIso U.property M).inv ≫ G.map (F.map f) ≫
        (affineModuleSectionsIso U.property N).hom := by
    rw [affineModuleSectionsIso_naturality]
    simp only [Iso.inv_hom_id_assoc]
  apply (ModuleCat.mono_iff_injective _).mp
  rw [comparison]
  infer_instance

/-- Monicity of the quasi-coherent pullback on every actual affine chart
implies monicity of the original native module-sheaf morphism. -/
theorem affineLocal_monoUnderlying {X : Scheme.{u}}
    {M N : quasiCoherentModulesPseudofunctor.obj (.mk (op X))} (f : M ⟶ N)
    (localMono : ∀ U : X.affineOpens,
      Mono ((quasiCoherentModulesPseudofunctor.map U.property.fromSpec.op.toLoc).toFunctor.map f)) :
    Mono f.hom := by
  apply module_mono_of_affine_sections f.hom
  intro U
  letI := localMono U
  haveI : Mono ((pullback U.property.fromSpec).map f.hom) :=
    affineQuasiCoherent_monoUnderlying
      ((quasiCoherentModulesPseudofunctor.map U.property.fromSpec.op.toLoc).toFunctor.map f)
  exact affine_sections_injective_of_pullback_mono f.hom U

end SHIGURE.SchemeDescent
