import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction
import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentLimit

/-! # Reconstruction on a filtered declaration cover (Theorem 22.2)

## Implementation notes

Use the strict limit from Theorem 13.2, so a cone retains all elements of
every carrier in its selected theory. Replacing each vertex by its table
category gives a naturally isomorphic diagram. The comparison below
identifies each projection with the specified restriction followed by
actual reading. Thus its effect on maps is fixed as well as on objects.
-/

noncomputable section

universe u v w z

namespace SHIGURE.Reconstruction.Stages

open CategoryTheory CategoryTheory.Limits Opposite DeclarationContext StrictMatching

section Transport

variable {J : Type v} [Category.{w} J] {C : Type u} [Category.{z} C]
    (D : J ⥤ C) {L : J → C} (e : ∀ i, D.obj i ≅ L i)

/-- Transport the arrows of a diagram to prescribed isomorphic vertices. -/
def transport : J ⥤ C where
  obj := L
  map {i j} f := (e i).inv ≫ D.map f ≫ (e j).hom
  map_id i := by rw [D.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {i j k} f g := by
    rw [D.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

/-- The diagram comparison uses exactly the supplied isomorphism at each vertex. -/
def transportIso : D ≅ transport D e :=
  NatIso.ofComponents e fun {i j} f => by
    change D.map f ≫ (e j).hom = (e i).hom ≫ (e i).inv ≫ D.map f ≫ (e j).hom
    rw [Iso.hom_inv_id_assoc]

end Transport

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index] (h : Fragments.Filtered c)

/-- At each stage the whole selected signature is read, including all Laws there. -/
def stageIso (i : c.Indexᵒᵖ) :
    (Fragments.diagram h).obj i ≅ Cat.of (LocalModel (Selected.theory (c.piece i.unop))) :=
  LocalModel.modelIso _

/-- The inverse system consists of independently defined local categories. -/
def diagram : c.Indexᵒᵖ ⥤ Cat.{u, u+1} :=
  transport (Fragments.diagram h) (stageIso h)

/-- The transition maps assemble, restrict along actual names and read at the earlier stage. -/
theorem transition {i j : c.Index} (f : i ≤ j) :
    (diagram h).map (homOfLE f).op =
      (LocalModel.assembly (Selected.theory (c.piece j)) ⋙
        Selected.modelRestriction (h.mono f) ⋙
        LocalModel.reading (Selected.theory (c.piece i))).toCatHom := rfl

/-- Stagewise reading is a natural isomorphism, including on arbitrary arrows. -/
def diagramIso : Fragments.diagram h ≅ diagram h :=
  transportIso (Fragments.diagram h) (stageIso h)

/-- The cone with the original native models at the vertex. -/
def cone : Cone (diagram h) :=
  (Cones.postcompose (diagramIso h).hom).obj (Fragments.cone h)

/-- Theorem 22.2 with Setting 13.1. This cone is limiting in the category of categories. -/
def limit : IsLimit (cone h) :=
  (IsLimit.postcomposeHomEquiv (diagramIso h) (Fragments.cone h)).symm (Fragments.limit h)

variable {h} (s : Cone (diagram h)) (p : IsLimit s)

/-- Reconstruction and reading with an arbitrary chosen inverse limit of the table categories. -/
def comparison : Cat.of (Native U) ≅ s.pt :=
  (limit h).conePointUniqueUpToIso p

/-- Each projection of the recovered family reads the original restriction. -/
theorem comparison_at (i : c.Index) :
    (comparison s p).hom ≫ s.π.app (op i) =
      (Selected.modelRestriction (c.subset i) ⋙ LocalModel.reading _).toCatHom :=
  (limit h).conePointUniqueUpToIso_hom_comp p (op i)

/-- Equation (22.2) for compatible fragment families with the two global endpoints fixed. -/
def homEquiv (A B : Native U) :
    (A ⟶ B) ≃ ((comparison s p).hom.toFunctor.obj A ⟶ (comparison s p).hom.toFunctor.obj B) :=
  (Cat.equivOfIso (comparison s p)).fullyFaithfulFunctor.homEquiv

/-- The fragment Hom bijection is induced by the very comparison with those projections. -/
theorem homEquiv_apply {A B : Native U} (f : A ⟶ B) :
    homEquiv s p A B f = (comparison s p).hom.toFunctor.map f := rfl

end SHIGURE.Reconstruction.Stages
