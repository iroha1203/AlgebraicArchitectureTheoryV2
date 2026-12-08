import Formal.SHIGURE.Part2.Families.StructuredOperationDescent
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Effective descent for isomorphisms of quasi-coherent modules -/

universe u v

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent

/-- Inverses of actual isomorphisms preserve an ordinary square. This
abstract cancellation avoids identifying any canonical descent objects. -/
private theorem iso_square_inverse {C : Type*} [Category C] {A B U V : C}
    (u : A ≅ B) (v : U ≅ V) (a : A ⟶ U) (b : B ⟶ V)
    (h : u.hom ≫ b = a ≫ v.hom) : u.inv ≫ a = b ≫ v.inv := by
  apply (cancel_epi u.hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun k => k ≫ v.inv) h.symm

/-- The actual cover transitions commute with each local module isomorphism. -/
def ModuleIsoCoverCompatible {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M N : X.Modules) (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (e : ∀ r, (Scheme.Modules.pullback (cover.f r)).obj M ≅
      (Scheme.Modules.pullback (cover.f r)).obj N) : Prop :=
  ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
      (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
      (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q),
      (Scheme.Modules.pullback p).map (e r).hom ≫
          RealizationFamilies.canonicalModuleTransition cover N hN q p v hp hv =
        RealizationFamilies.canonicalModuleTransition cover M hM q p v hp hv ≫
          (Scheme.Modules.pullback v).map (e l).hom

/-- The existing full module-map descent applied to the forward and inverse
families produces a whole module isomorphism with its original local isos.
Only ordinary squares are inputs; both inverse identities are reflected. -/
theorem exists_moduleIso_of_fppf_compatible {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M N : X.Modules) (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (e : ∀ r, (Scheme.Modules.pullback (cover.f r)).obj M ≅
      (Scheme.Modules.pullback (cover.f r)).obj N)
    (comm : ModuleIsoCoverCompatible cover M N hM hN e) :
    ∃ a : M ≅ N, ∀ r, (Scheme.Modules.pullback (cover.f r)).mapIso a = e r := by
  obtain ⟨h, rh⟩ := RealizationFamilies.exists_moduleMap_of_fppf_compatible cover hM hN
    (fun r => (e r).hom) comm
  obtain ⟨k, rk⟩ := RealizationFamilies.exists_moduleMap_of_fppf_compatible cover hN hM
    (fun r => (e r).inv) (by
      intro Y q r l p v hp hv
      exact iso_square_inverse ((Scheme.Modules.pullback p).mapIso (e r))
        ((Scheme.Modules.pullback v).mapIso (e l)) _ _ (comm q p v hp hv))
  have hk : h ≫ k = 𝟙 M := by
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover hM hM
    intro r
    rw [CategoryTheory.Functor.map_comp, rh r, rk r, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have kh : k ≫ h = 𝟙 N := by
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover hN hN
    intro r
    rw [CategoryTheory.Functor.map_comp, rk r, rh r, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  refine ⟨⟨h, k, hk, kh⟩, ?_⟩
  intro r
  exact Iso.ext (rh r)

end SHIGURE.PolynomialRealizations
