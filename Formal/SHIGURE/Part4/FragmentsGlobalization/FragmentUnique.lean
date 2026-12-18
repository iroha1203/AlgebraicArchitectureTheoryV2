import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentAssemble

/-! # Joint faithfulness on functors in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} (s : Limits.Cone (diagram h))

omit [Preorder c.Index] in
/-- Projected functors determine the entire functor, even when
the comparison of arrow images must transport both endpoints. -/
theorem projected_ext {C : Type w} [Category.{t} C] {F G : C ⥤ OrdinaryMatch c.piece}
    (e : ∀ i : c.Index, F ⋙ OrdinaryMatch.project i = G ⋙ OrdinaryMatch.project i) :
    F = G := by
  have h (A : C) : F.obj A = G.obj A :=
    OrdinaryMatch.ext fun i => Functor.congr_obj (e i) A
  refine CategoryTheory.Functor.ext h ?_
  intro A B f
  apply OrdinaryMatch.Hom.ext
  intro i
  change (OrdinaryMatch.project i).map (F.map f) =
    (OrdinaryMatch.project i).map (_ ≫ _ ≫ _)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom (e i) f

/-- A functor with the prescribed restrictions is unique. -/
theorem unique (F : s.pt ⥤ Native U)
    (e : ∀ i, F ⋙ Selected.modelRestriction (c.subset i) = leg s i) :
    F = assemble s ⋙ c.ordinaryGlue := by
  have k : F ⋙ c.ordinaryRead = assemble s := by
    apply projected_ext (c := c)
    intro i
    rw [Functor.assoc,c.ordinaryRead_project,e,assemble_project]
  rw [← k,Functor.assoc,c.ordinaryRead_comp_glue,Functor.comp_id]

end SHIGURE.Fragments
