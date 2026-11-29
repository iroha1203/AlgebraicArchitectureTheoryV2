import Formal.SHIGURE.Part2.Schemes.AffineQuasiCoherentFiber
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! # Underlying monomorphisms on an affine scheme

On a spectrum, the equivalence with coefficient modules detects injective
maps in the quasi-coherent category. The actual tilde map is injective on
localized sections, so the underlying scheme-module map is also mono.
No assertion about arbitrary full subcategories is needed.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules

noncomputable section
universe u

/-- A mono in the affine quasi-coherent fiber is a mono of the actual
module sheaves, without a finite-generation or flatness hypothesis. -/
theorem affineQuasiCoherent_monoUnderlying {R : CommRingCat.{u}}
    {M N : (show ObjectProperty (Spec R).Modules from IsQuasiCoherentModule).FullSubcategory}
    (f : M ⟶ N) [Mono f] : Mono f.hom := by
  let e := affineTildeEquivalence R
  let g := e.inverse.map f
  haveI : Mono g := inferInstance
  have hg : Function.Injective g.hom := (ModuleCat.mono_iff_injective g).mp inferInstance
  haveI : Mono (tilde.map g) := by
    constructor
    intro P a b h
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    apply Subtype.ext
    funext p
    apply LocalizedModule.map_injective p.1.asIdeal.primeCompl g.hom hg
    exact congrArg (fun k : P ⟶ tilde (e.inverse.obj N) => ((k.val.app (op U)) x).1 p) h
  let cM := ((show ObjectProperty (Spec R).Modules from IsQuasiCoherentModule).ι).mapIso
    (e.counitIso.app M)
  let cN := ((show ObjectProperty (Spec R).Modules from IsQuasiCoherentModule).ι).mapIso
    (e.counitIso.app N)
  have h : tilde.map g ≫ cN.hom = cM.hom ≫ f.hom :=
    congrArg (fun k => k.hom) (e.counitIso.hom.naturality f)
  have hf : f.hom = cM.inv ≫ tilde.map g ≫ cN.hom := by
    rw [h, ← Category.assoc, cM.inv_hom_id, Category.id_comp]
  rw [hf]
  infer_instance

end
end SHIGURE.SchemeDescent
