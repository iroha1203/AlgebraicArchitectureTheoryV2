import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransitionFibers
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleStructuralExt

/-! # Identity law for the genuine atlas-module test functor -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Using the same chart on both sides reduces the identity structural comparison with its
pullback unit constraint. -/
private theorem structuralAlongIso_id (s : StackAtlasLocalLifts F x T)
    [IsIso ((𝟙 T : T ⟶ T).fiber)] {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    s.structuralAlongIso s (𝟙 T) q q (Category.comp_id q) i a ha i a ha r r hr hr = Iso.refl _ := by
  simp only [structuralAlongIso, stackPullFiberIso_id, Iso.refl_trans, Iso.self_symm_id]

/-- The generated structural module arrow preserves the true identity,
including the original pseudofunctor unit constraints. -/
theorem comparisonAlongArrow_id (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) [IsIso ((𝟙 T : T ⟶ T).fiber)] :
    s.comparisonAlongArrow s A (𝟙 T) =
      𝟙 (⟨T.base,s.descendedModule A⟩ : CoGrothendieck quasiCoherentModulesPseudofunctor.{u}) := by
  apply atlasGrothModuleHom_ext_to s.cover (s.comparisonAlongArrow s A (𝟙 T))
    (𝟙 (⟨T.base,s.descendedModule A⟩ : CoGrothendieck quasiCoherentModulesPseudofunctor)) rfl (fun i => s.cover.f i)
    (fun i => Category.comp_id _) (fun i => Category.comp_id _)
  intro i
  let l := s.linearTestIsoAt A (s.cover.f i) i (𝟙 _) (Category.id_comp _)
    (s.leg i) (Category.id_comp _)
  apply (cancel_mono l.hom).1
  have h := s.comparisonAlongArrow_linearTest s A (𝟙 T)
    (s.cover.f i) (s.cover.f i) (Category.comp_id _)
    i (𝟙 _) (Category.id_comp _) i (𝟙 _) (Category.id_comp _)
    (s.leg i) (s.leg i) (Category.id_comp _) (Category.id_comp _)
  have hδ := s.structuralAlongIso_id (s.cover.f i) i (𝟙 _) (Category.id_comp _)
    (s.leg i) (Category.id_comp _)
  have hα := (congrArg (fun e => A.hom (s.leg i) (s.leg i) e.hom) hδ).trans
    (A.hom_id (s.leg i))
  have hχ := h.trans ((congrArg (l.hom ≫ ·) hα).trans (Category.comp_id _))
  have hI := (congrArg (· ≫ l.hom)
    (stackPullFiber_id (⟨T.base,s.descendedModule A⟩ :
      CoGrothendieck quasiCoherentModulesPseudofunctor.{u}) (s.cover.f i))).trans
      (Category.id_comp _)
  have hfinal := hχ.trans hI.symm
  with_reducible exact hfinal

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
