import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralLimit

/-! # Reconstruction on a filtered declaration cover (Theorem 22.2)

## Implementation notes

Use the strict limit from Theorem 13.2, so a cone retains all elements of
every carrier in its selected theory. Replacing each vertex by its table
category gives a naturally isomorphic diagram. The comparison below
identifies each projection with the specified restriction followed by
actual reading. The original category indexes all diagrams, even when
distinct arrows induce the same inclusion of declarations.
-/

noncomputable section

universe u z

namespace SHIGURE.Reconstruction.Stages

open CategoryTheory CategoryTheory.Limits Opposite DeclarationContext StrictMatching

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Category.{z} c.Index] (h : Fragments.General.Inclusions c)

/-- At each stage the whole selected signature is read, including all Laws there. -/
def stageIso (i : c.Indexᵒᵖ) :
    (Fragments.General.models h).obj i ≅ Cat.of (LocalModel (Selected.theory (c.piece i.unop))) :=
  LocalModel.modelIso _

/-- The inverse system consists of independently defined local categories. -/
def diagram : c.Indexᵒᵖ ⥤ Cat.{u, u+1} :=
  (Fragments.General.models h).copyObj _ (stageIso h)

/-- The transition maps assemble, restrict along actual names and read at the earlier stage. -/
theorem transition {i j : c.Index} (f : i ⟶ j) :
    (diagram h).map f.op =
      (LocalModel.assembly (Selected.theory (c.piece j)) ⋙
        Selected.modelRestriction (h.along f) ⋙
        LocalModel.reading (Selected.theory (c.piece i))).toCatHom := rfl

/-- Parallel arrows remain in the indexing category. Only the model transition
functors agree, because they are induced by inclusions of declarations. -/
theorem parallel {i j : c.Index} (f g : i ⟶ j) :
    (diagram h).map f.op = (diagram h).map g.op := rfl

/-- Stagewise reading is a natural isomorphism, including on arbitrary arrows. -/
def diagramIso : Fragments.General.models h ≅ diagram h :=
  (Fragments.General.models h).isoCopyObj _ (stageIso h)

/-- The cone with the original native models at the vertex. -/
def cone : Cone (diagram h) :=
  (Cones.postcompose (diagramIso h).hom).obj (Fragments.General.canonical h)

variable [IsFiltered c.Index]

/-- Theorem 22.2 with Setting 13.1. This cone is limiting in the category of categories. -/
def limit : IsLimit (cone h) :=
  (IsLimit.postcomposeHomEquiv (diagramIso h) (Fragments.General.canonical h)).symm (Fragments.General.universal h)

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

section Order

variable {d : DeclarationCover U} [Preorder d.Index] (k : Fragments.Filtered d)

/-- The directed-order form used in the proof of Theorem 13.2 is included verbatim. -/
def orderLimit :
    IsLimit (cone (c := d) (show Fragments.General.Inclusions d from
      ⟨fun f => k.mono (leOfHom f)⟩)) := by
  haveI : Nonempty d.Index := k.inhabited
  haveI : IsDirectedOrder d.Index := ⟨k.later⟩
  exact limit _

end Order

end SHIGURE.Reconstruction.Stages
