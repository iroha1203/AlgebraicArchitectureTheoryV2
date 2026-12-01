import Formal.SHIGURE.Part1.TotalModels
import Formal.SHIGURE.Part2.Realizations.CoefficientModels
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Semantic changes and their endpoints

Setting 7.1 and Construction 7.4. The underlying category keeps all semantic
maps; taking the core happens only after forming the arrow category.

## Implementation notes

The total category is mathlib's contravariant Grothendieck construction.
The arrow presentation is used for convenient endpoint APIs and is compared
with the functor presentation in `ChangeNerve`. No invertibility is imposed
on an object of the change groupoid.
-/

open CategoryTheory

universe u v w z t h

namespace SHIGURE.SemanticChanges

/-- Construction 7.4: models and invertible comparisons. -/
abbrev ModelGroupoid (C : Type u) [Category.{v} C] := Core C

/-- Construction 7.4: all changes and their invertible commuting squares. -/
abbrev ChangeGroupoid (C : Type u) [Category.{v} C] := Core (Arrow C)

variable (C : Type u) [Category.{v} C]

/-- The source endpoint of a change, retaining invertible comparisons. -/
def source : ChangeGroupoid C ⥤ ModelGroupoid C := (Arrow.leftFunc : Arrow C ⥤ C).core

/-- The target endpoint of a change, retaining invertible comparisons. -/
def target : ChangeGroupoid C ⥤ ModelGroupoid C := (Arrow.rightFunc : Arrow C ⥤ C).core

/-- Every semantic map, including noninjective ones, is a change object. -/
def change {A B : C} (h : A ⟶ B) : ChangeGroupoid C := ⟨Arrow.mk h⟩

/-- Read the semantic source of the change made from a map. -/
@[simp] theorem source_change {A B : C} (h : A ⟶ B) :
    (source C).obj (change C h) = ⟨A⟩ := rfl

/-- Read the semantic target of the change made from a map. -/
@[simp] theorem target_change {A B : C} (h : A ⟶ B) :
    (target C).obj (change C h) = ⟨B⟩ := rfl

variable {C} {D : Type w} [Category.{z} D]

/-- Coefficient change and declaration restriction act on each endpoint and map. -/
def mapChanges (F : C ⥤ D) : ChangeGroupoid C ⥤ ChangeGroupoid D := F.mapArrow.core

/-- A change is sent to the actual image of its semantic map. -/
@[simp] theorem mapChanges_change (F : C ⥤ D) {A B : C} (h : A ⟶ B) :
    (mapChanges F).obj (change C h) = change D (F.map h) := rfl

/-- Endpoint evaluation commutes with every semantic transport functor. -/
theorem mapChanges_source (F : C ⥤ D) :
    mapChanges F ⋙ source D = source C ⋙ F.core := by
  rfl

/-- Endpoint evaluation commutes with every semantic transport functor. -/
theorem mapChanges_target (F : C ⥤ D) :
    mapChanges F ⋙ target D = target C ⋙ F.core := by
  rfl

/-- The comparison isomorphism induced by a natural isomorphism of semantic
transport functors, acting on both endpoints of each change. -/
def mapChangesIso {F G : C ⥤ D} (e : F ≅ G) : mapChanges F ≅ mapChanges G :=
  ((Functor.mapArrowFunctor C D).mapIso e).core

/-- Identity semantic transport fixes the entire change groupoid. -/
def mapChangesId (C : Type u) [Category.{v} C] : mapChanges (𝟭 C) ≅ 𝟭 (ChangeGroupoid C) :=
  NatIso.ofComponents (fun x => Core.isoMk (Arrow.isoMk (Iso.refl _) (Iso.refl _))) (by
    intro x y f
    apply Core.hom_ext
    apply Arrow.hom_ext <;> simp [mapChanges])

/-- Two successive transports act by their actual composite semantic functor. -/
def mapChangesComp {E : Type t} [Category.{h} E] (F : C ⥤ D) (G : D ⥤ E) :
    mapChanges (F ⋙ G) ≅ mapChanges F ⋙ mapChanges G :=
  NatIso.ofComponents (fun x => Core.isoMk (Arrow.isoMk (Iso.refl _) (Iso.refl _))) (by
    intro x y f
    apply Core.hom_ext
    apply Arrow.hom_ext <;> simp [mapChanges])

/-- Transport in the core agrees with transport in its underlying category. -/
@[simp] private theorem core_eqToHom_iso_hom {A B : Core C} (e : A = B) :
    (eqToHom e).iso.hom = eqToHom (congrArg Core.of e) := by
  subst e
  rfl

/-- Equality transport on arrows has the induced source transport. -/
@[simp] private theorem arrow_eqToHom_left {A B : Arrow C} (e : A = B) :
    (eqToHom e).left = eqToHom (congrArg (fun X : Arrow C => X.left) e) := by
  subst e
  rfl

/-- Equality transport on arrows has the induced target transport. -/
@[simp] private theorem arrow_eqToHom_right {A B : Arrow C} (e : A = B) :
    (eqToHom e).right = eqToHom (congrArg (fun X : Arrow C => X.right) e) := by
  subst e
  rfl

/-- Construction 7.4: applying coefficient change or context restriction to
both endpoints produces a pseudofunctor on the whole change groupoid. -/
def changeFamily {B : Type t} [Category.{h} B]
    (F : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,max u v} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (ChangeGroupoid (F.obj (.mk b))))
    (fun f => (mapChanges (F.map f.toLoc).toFunctor).toCatHom)
    (fun b => Cat.Hom.isoMk
      (mapChangesIso (Cat.Hom.toNatIso (F.mapId (.mk b))) ≪≫ mapChangesId _))
    (fun f g => Cat.Hom.isoMk
      (mapChangesIso (Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)) ≪≫
        mapChangesComp _ _)) ?_ ?_ ?_
  · intro b₀ b₁ b₂ b₃ f g h
    have hc := F.map₂_associator f.toLoc g.toLoc h.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Core.hom_ext
    apply Arrow.hom_ext
    · simpa [mapChangesIso, mapChangesComp, mapChanges,
        Bicategory.Strict.associator_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using
        congrArg (fun η => η.toNatTrans.app x.of.left) hc.symm
    · simpa [mapChangesIso, mapChangesComp, mapChanges,
        Bicategory.Strict.associator_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using
        congrArg (fun η => η.toNatTrans.app x.of.right) hc.symm
  · intro b₀ b₁ f
    have hc := F.map₂_left_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Core.hom_ext
    apply Arrow.hom_ext
    · simpa [mapChangesIso, mapChangesId, mapChangesComp, mapChanges,
        Bicategory.Strict.leftUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using
        congrArg (fun η => η.toNatTrans.app x.of.left) hc.symm
    · simpa [mapChangesIso, mapChangesId, mapChangesComp, mapChanges,
        Bicategory.Strict.leftUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using
        congrArg (fun η => η.toNatTrans.app x.of.right) hc.symm
  · intro b₀ b₁ f
    have hc := F.map₂_right_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Core.hom_ext
    apply Arrow.hom_ext
    · simpa [mapChangesIso, mapChangesId, mapChangesComp, mapChanges,
        Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using
        congrArg (fun η => η.toNatTrans.app x.of.left) hc.symm
    · simpa [mapChangesIso, mapChangesId, mapChangesComp, mapChanges,
        Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom] using
        congrArg (fun η => η.toNatTrans.app x.of.right) hc.symm

/-- Setting 7.1: a weak contravariant theory action, with all coherence carried
by mathlib's pseudofunctor rather than by a separate certificate. -/
abbrev TheorySemantics (J : Type u) [Category.{v} J] :=
  Pseudofunctor (LocallyDiscrete Jᵒᵖ) Cat.{z,w}

/-- Setting 7.1: the total category with objects `(theory, realization)`. -/
abbrev TotalCategory {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J) :=
  Pseudofunctor.CoGrothendieck F

/-- The actual state component of a theory-changing arrow. -/
def totalState {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J)
    {A B : TotalCategory F} (h : A ⟶ B) :
    A.fiber ⟶ (F.map h.base.op.toLoc).toFunctor.obj B.fiber := h.fiber

/-- The identity state component is the inverse unit comparison, i.e. `η`. -/
theorem totalState_id {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J)
    (A : TotalCategory F) :
    totalState F (𝟙 A) = (F.mapId ⟨Opposite.op A.base⟩).inv.toNatTrans.app A.fiber := rfl

/-- Composition is `h`, followed by the pulled-back `k`, followed by `κ`. -/
theorem totalState_comp {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J)
    {A B E : TotalCategory F} (h : A ⟶ B) (k : B ⟶ E) :
    totalState F (h ≫ k) = h.fiber ≫
      (F.map h.base.op.toLoc).toFunctor.map k.fiber ≫
      (F.mapComp k.base.op.toLoc h.base.op.toLoc).inv.toNatTrans.app E.fiber := rfl

/-- The set realization of Setting 7.1 uses the existing quotient-independent
theory semantics of Theorem 2.4 and Construction 2.5. -/
noncomputable def setTheorySemantics : TheorySemantics Theory.{u} :=
  Theory.modelSemantics.toPseudoFunctor'

/-- The set implementation is exactly the preexisting total model category. -/
theorem setTotalCategory_eq : TotalCategory setTheorySemantics = TotalModel.{u} := rfl

end SHIGURE.SemanticChanges
