import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullbackPseudofunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientDiagrams

/-!
# Weak coefficient change of primitive diagrams

The unit and composition of coefficient change act on both primitive
structures by the original structure comparisons. Their carrier squares
follow from the unit and composition of the display and from naturality of
the carrier comparisons on the original, possibly noninvertible state.
-/

universe b h w c hw hc

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientDiagrams

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type b} [Category.{h} B]
  (W : Pseudofunctor (LocallyDiscrete B) Cat.{hw,w})
  (C : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}) (p : FamilyComparison W C)

/-- Use the given coefficient functors on structures and carriers at one base arrow. -/
abbrev diagramReindex {a b : B} (f : a ⟶ b) : RawDiagram (p.app a) ⥤ RawDiagram (p.app b) :=
  rawDiagramMap (W.map f.toLoc).toFunctor (C.map f.toLoc).toFunctor (p.naturality f)

/-- The two structure unit components compare the identity transport with the original diagram. -/
def diagramUnit (a : B) : diagramReindex W C p (𝟙 a) ≅ 𝟭 (RawDiagram (p.app a)) :=
  NatIso.ofComponents (fun x => Core.isoMk (Comma.isoMk
      ((Cat.Hom.toNatIso (W.mapId ⟨a⟩)).app x.of.left)
      ((Cat.Hom.toNatIso (W.mapId ⟨a⟩)).app x.of.right) (by
        change (p.app a).map _ ≫ x.of.hom =
          ((p.naturality (𝟙 a)).hom.app x.of.left ≫ (C.map (𝟙 a).toLoc).toFunctor.map x.of.hom ≫
            (p.naturality (𝟙 a)).inv.app x.of.right) ≫ (p.app a).map _
        have hl := p.unit a x.of.left
        have hr := p.unit a x.of.right
        dsimp at hl hr ⊢
        rw [← hl, ← hr]
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
        simp))) (by
      intro x y k
      apply Core.hom_ext
      apply Comma.hom_ext
      · exact (W.mapId ⟨a⟩).hom.toNatTrans.naturality k.iso.hom.left
      · exact (W.mapId ⟨a⟩).hom.toNatTrans.naturality k.iso.hom.right)

/-- The structure compositors compare transport along a composite with the two successive steps. -/
def diagramComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    diagramReindex W C p (f ≫ g) ≅ diagramReindex W C p f ⋙ diagramReindex W C p g :=
  NatIso.ofComponents (fun x => Core.isoMk (Comma.isoMk
      ((Cat.Hom.toNatIso (W.mapComp f.toLoc g.toLoc)).app x.of.left)
      ((Cat.Hom.toNatIso (W.mapComp f.toLoc g.toLoc)).app x.of.right) (by
        dsimp [diagramReindex, rawDiagramMap, Functor.core, Core.functorToCore, Comma.map]
        have hl := p.composition f g x.of.left
        have hr := p.composition f g x.of.right
        have hn := (C.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality x.of.hom
        dsimp at hl hr hn
        apply (cancel_mono ((p.naturality g).hom.app ((W.map f.toLoc).toFunctor.obj x.of.right) ≫
          (C.map g.toLoc).toFunctor.map ((p.naturality f).hom.app x.of.right))).mp
        simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
        rw [← hr, Iso.inv_hom_id_app_assoc, hn]
        have cancel := congrArg ((C.map g.toLoc).toFunctor.map) ((p.naturality f).inv_hom_id_app x.of.right)
        simp only [Functor.map_comp, Functor.map_id] at cancel
        rw [cancel]
        dsimp only [Functor.comp_obj]
        rw [Category.comp_id, reassoc_of% hl.symm]))) (by
      intro x y k
      apply Core.hom_ext
      apply Comma.hom_ext
      · exact (W.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality k.iso.hom.left
      · exact (W.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality k.iso.hom.right)

/-- The source component of an equality between transports is the structure equality transport. -/
private theorem diagramEqLeft {a b : B} {f g : a ⟶ b} (h : f = g) (x : RawDiagram (p.app a)) :
    ((eqToHom (congrArg (fun k => (diagramReindex W C p k).toCatHom) h)).toNatTrans.app x).iso.hom.left =
      (W.map₂ (eqToHom (congrArg (fun k : a ⟶ b => k.toLoc) h))).toNatTrans.app x.of.left := by
  subst g
  simp [rawDiagramMap]

/-- The target component of an equality between transports is the structure equality transport. -/
private theorem diagramEqRight {a b : B} {f g : a ⟶ b} (h : f = g) (x : RawDiagram (p.app a)) :
    ((eqToHom (congrArg (fun k => (diagramReindex W C p k).toCatHom) h)).toNatTrans.app x).iso.hom.right =
      (W.map₂ (eqToHom (congrArg (fun k : a ⟶ b => k.toLoc) h))).toNatTrans.app x.of.right := by
  subst g
  simp [rawDiagramMap]

/-- Raw primitive diagrams form a coefficient pseudofunctor. Projecting to both endpoints
recovers the associativity and unit laws of the given structure pseudofunctor. -/
def diagramFamily : Pseudofunctor (LocallyDiscrete B) Cat.{hw,max w hc} :=
  LocallyDiscrete.mkPseudofunctor
    (fun a => Cat.of (RawDiagram (p.app a)))
    (fun f => (diagramReindex W C p f).toCatHom)
    (fun a => Cat.Hom.isoMk (diagramUnit W C p a))
    (fun f g => Cat.Hom.isoMk (diagramComp W C p f g))
    (by
      intro a b c d f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply Core.hom_ext
      apply Comma.hom_ext
      · rw [diagramEqLeft W C p (Category.assoc f g h) x]
        exact congrArg (fun η => η.toNatTrans.app x.of.left) (W.map₂_associator f.toLoc g.toLoc h.toLoc).symm
      · rw [diagramEqRight W C p (Category.assoc f g h) x]
        exact congrArg (fun η => η.toNatTrans.app x.of.right) (W.map₂_associator f.toLoc g.toLoc h.toLoc).symm)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply Core.hom_ext
      apply Comma.hom_ext
      · rw [diagramEqLeft W C p (Category.id_comp f) x]
        exact congrArg (fun η => η.toNatTrans.app x.of.left) (W.map₂_left_unitor f.toLoc).symm
      · rw [diagramEqRight W C p (Category.id_comp f) x]
        exact congrArg (fun η => η.toNatTrans.app x.of.right) (W.map₂_left_unitor f.toLoc).symm)
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply Core.hom_ext
      apply Comma.hom_ext
      · rw [diagramEqLeft W C p (Category.comp_id f) x]
        exact congrArg (fun η => η.toNatTrans.app x.of.left) (W.map₂_right_unitor f.toLoc).symm
      · rw [diagramEqRight W C p (Category.comp_id f) x]
        exact congrArg (fun η => η.toNatTrans.app x.of.right) (W.map₂_right_unitor f.toLoc).symm)

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientDiagrams
