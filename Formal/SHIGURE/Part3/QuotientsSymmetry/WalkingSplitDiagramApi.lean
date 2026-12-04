import Formal.SHIGURE.Part3.QuotientsSymmetry.WalkingSplit

/-! # Generator API for split diagrams

Chapter 9.3 uses all comparisons of `J_split` diagrams. Evaluation and
reconstruction below expose the presentation API for the fixed-source and
fixed-quotient applications, without imposing invertibility on ordinary edges.
-/

universe u v

namespace SHIGURE.QuotientsSymmetry.WalkingSplit

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Presentation API: interpreting the evaluated generators recovers any diagram. -/
theorem diagram_evaluateDiagram (F : Shape ⥤ C) : diagram (evaluateDiagram F) = F := by
  apply CategoryTheory.Quotient.lift_unique' relations
  refine Paths.ext_functor (by funext x; cases x <;> rfl) ?_
  intro x y e
  cases e with
  | q =>
    simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
      diagram_map_q (evaluateDiagram F)
  | s =>
    simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
      diagram_map_s (evaluateDiagram F)

/-- Presentation API: the two generator components determine every natural transformation. -/
theorem diagramNatTrans_ext {F G : Shape ⥤ C} {τ υ : F ⟶ G}
    (hsource : τ.app source = υ.app source)
    (htarget : τ.app target = υ.app target) : τ = υ := by
  apply NatTrans.ext
  funext ⟨x⟩
  cases x
  · exact hsource
  · exact htarget

/-- Presentation API: extend the two generator comparison squares to every path.
Implementation notes: reconstruction transports the existing `Splitting.Hom`
interpretation; it retains exactly the specified components. -/
def diagramNatTrans (F G : Shape ⥤ C)
    (f : F.obj source ⟶ G.obj source) (g : F.obj target ⟶ G.obj target)
    (hq : F.map q ≫ g = f ≫ G.map q)
    (hs : F.map s ≫ f = g ≫ G.map s) : F ⟶ G :=
  eqToHom (diagram_evaluateDiagram F).symm ≫
    diagramComparison (⟨f, g, hq, hs⟩ : evaluateDiagram F ⟶ evaluateDiagram G) ≫
    eqToHom (diagram_evaluateDiagram G)

/-- Generator API normal form: read the supplied original-state comparison. -/
@[simp] theorem diagramNatTrans_app_source (F G : Shape ⥤ C)
    (f : F.obj source ⟶ G.obj source) (g : F.obj target ⟶ G.obj target)
    (hq : F.map q ≫ g = f ≫ G.map q)
    (hs : F.map s ≫ f = g ≫ G.map s) :
    (diagramNatTrans F G f g hq hs).app source = f := by
  simp only [diagramNatTrans, NatTrans.comp_app, eqToHom_app, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

/-- Generator API normal form: read the supplied quotient-state comparison. -/
@[simp] theorem diagramNatTrans_app_target (F G : Shape ⥤ C)
    (f : F.obj source ⟶ G.obj source) (g : F.obj target ⟶ G.obj target)
    (hq : F.map q ≫ g = f ≫ G.map q)
    (hs : F.map s ≫ f = g ≫ G.map s) :
    (diagramNatTrans F G f g hq hs).app target = g := by
  simp only [diagramNatTrans, NatTrans.comp_app, eqToHom_app, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

/-- Presentation API: invertible generator components extend to a natural isomorphism.
Only comparisons are invertible; the quotient and section remain ordinary arrows. -/
def diagramNatIso (F G : Shape ⥤ C)
    (f : F.obj source ≅ G.obj source) (g : F.obj target ≅ G.obj target)
    (hq : F.map q ≫ g.hom = f.hom ≫ G.map q)
    (hs : F.map s ≫ f.hom = g.hom ≫ G.map s) : F ≅ G :=
  NatIso.ofComponents
    (fun x => by
      rcases x with ⟨x⟩
      cases x
      · exact f
      · exact g)
    (by
      intro ⟨x⟩ ⟨y⟩ k
      have h := (diagramNatTrans F G f.hom g.hom hq hs).naturality k
      cases x <;> cases y <;>
        simpa only [diagramNatTrans, NatTrans.comp_app, eqToHom_app, eqToHom_refl,
          Category.id_comp, Category.comp_id, diagramComparison] using h)

/-- Generator API normal form for original-state isomorphisms. -/
@[simp] theorem diagramNatIso_hom_app_source (F G : Shape ⥤ C)
    (f : F.obj source ≅ G.obj source) (g : F.obj target ≅ G.obj target)
    (hq : F.map q ≫ g.hom = f.hom ≫ G.map q)
    (hs : F.map s ≫ f.hom = g.hom ≫ G.map s) :
    (diagramNatIso F G f g hq hs).hom.app source = f.hom := rfl

/-- Generator API normal form for quotient-state isomorphisms. -/
@[simp] theorem diagramNatIso_hom_app_target (F G : Shape ⥤ C)
    (f : F.obj source ≅ G.obj source) (g : F.obj target ≅ G.obj target)
    (hq : F.map q ≫ g.hom = f.hom ≫ G.map q)
    (hs : F.map s ≫ f.hom = g.hom ≫ G.map s) :
    (diagramNatIso F G f g hq hs).hom.app target = g.hom := rfl

end SHIGURE.QuotientsSymmetry.WalkingSplit
