import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleComparisons

/-! # Recovering the single original atlas module from its generated family -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
universe u
/-- Quasi-coherent pullback retains both unit constraints used to recover the original atlas
module. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The one-component identity cover supplies the atlas point with its tautological local
lift. -/
private def atlasIdentityFppfCover (T : Scheme.{u}) : FppfCover.{u,u} T where
  I₀ := PUnit.{u+1}
  X _ := T
  f _ := 𝟙 T
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => ⟨PUnit.unit,x,rfl⟩, fun _ => ⟨inferInstance,inferInstance⟩⟩

/-- The distinguished atlas point has its tautological genuine local lift. -/
def StackAtlasLocalLifts.atlasIdentity {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    (x : F.obj (.mk (op X))) : StackAtlasLocalLifts F x ⟨X,x⟩ where
  cover := atlasIdentityFppfCover X
  leg _ := 𝟙 X
  comparison _ := Iso.refl _

namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} (A : StackAtlasModuleAction F x)

/-- Effective descent of the tautological lift recovers the original
module, using the two actual pullback unit constraints. -/
def tautologicalModuleIso : (StackAtlasLocalLifts.atlasIdentity x).descendedModule A ≅ A.module :=
  ((Cat.Hom.toNatIso (Q.mapId (.mk (op X)))).symm.app
    ((StackAtlasLocalLifts.atlasIdentity x).descendedModule A)) ≪≫
  (StackAtlasLocalLifts.atlasIdentity x).descendedLocalIso A PUnit.unit ≪≫
  (Cat.Hom.toNatIso (Q.mapId (.mk (op X)))).app A.module

/-- The actual source constructed at the atlas recovers its single
original input module. No image or all-test source is an input. -/
def originalModuleIso
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f)) :
    (testLifts atlas ⟨X,x⟩).descendedModule A ≅ A.module :=
  (testLifts atlas ⟨X,x⟩).changeLifts (StackAtlasLocalLifts.atlasIdentity x) A ≪≫
    A.tautologicalModuleIso

end StackAtlasModuleAction
end SHIGURE.SchemeDescent
