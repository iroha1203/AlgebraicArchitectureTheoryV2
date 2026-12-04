import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointCartesian

/-! # Recovery of independent endpoint data from every total isomorphism

Setting 7.1's total arrows factor through the inclusion of the source fiber
and the canonical Cartesian lift. Consequently every total isomorphism
determines an isomorphism in its original source fiber, as well as its
projected theory isomorphism.

Implementation notes: recovery uses mathlib's `HasFibers.Fib.isoMk` after
composing with the inverse Cartesian lift. This derives state invertibility
from the total isomorphism and reuses the existing fiber equivalence; an
additional state-invertibility or coherence certificate is unnecessary.
-/
universe u v w z
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory
variable {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J)

/-- Every total arrow factors through its actual fiber arrow and the canonical Cartesian lift. -/
theorem total_hom_factorization {X Y : TotalCategory F} (f : X ⟶ Y) :
    (Pseudofunctor.CoGrothendieck.ι F X.base).map f.fiber ≫
      Pseudofunctor.CoGrothendieck.cartesianLift Y.fiber f.base = f := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
  simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.ι,
    F.mapComp_id_right_inv_app, CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso,
    PrelaxFunctor.map₂_eqToHom, ← CategoryTheory.Cat.Hom₂.comp_app]

namespace TotalEndpointIso
variable {F} {X Y : TotalCategory F}

/-- The projected theory isomorphism removes the nonvertical part of any total isomorphism. -/
private def verticalIso (e : X ≅ Y) :
    X ≅ Pseudofunctor.CoGrothendieck.domainCartesianLift Y.fiber e.hom.base :=
  e ≪≫ (totalCartesianIso F ((Pseudofunctor.CoGrothendieck.forget F).mapIso e)
    Y.fiber).symm

/-- The remaining total isomorphism lies over the identity of the source theory. -/
private theorem verticalIso_hom_lift (e : X ≅ Y) :
    Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F)
      (𝟙 X.base) (verticalIso e).hom := by
  apply IsHomLift.of_fac _ _ _ rfl rfl
  have h : (𝟙 X.base) = e.hom.base ≫ e.inv.base :=
    (congrArg (fun f : X ⟶ X => f.base) e.hom_inv_id).symm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (𝟙 X.base) = e.hom.base ≫ (totalCartesianIso F
    ((Pseudofunctor.CoGrothendieck.forget F).mapIso e) Y.fiber).inv.base
  rw [totalCartesianIso_inv_base]
  exact h

/-- Recover independent endpoint data from any total isomorphism, using the original fibers. -/
def ofIso (e : X ≅ Y) : TotalEndpointIso F X Y where
  theoryIso := (Pseudofunctor.CoGrothendieck.forget F).mapIso e
  stateIso := HasFibers.Fib.isoMk
    (p := Pseudofunctor.CoGrothendieck.forget F) (verticalIso e) (verticalIso_hom_lift e)

/-- Recovery retains the whole theory isomorphism obtained from the existing projection functor. -/
@[simp] theorem ofIso_theoryIso (e : X ≅ Y) :
    (ofIso e).theoryIso = (Pseudofunctor.CoGrothendieck.forget F).mapIso e := rfl

/-- The recovered theory hom is the original total hom's base component. -/
@[simp] theorem ofIso_theoryIso_hom (e : X ≅ Y) :
    (ofIso e).theoryIso.hom = e.hom.base := rfl

/-- The recovered theory inverse is the original inverse total arrow's base component. -/
@[simp] theorem ofIso_theoryIso_inv (e : X ≅ Y) :
    (ofIso e).theoryIso.inv = e.inv.base := rfl

/-- Recovery retains the whole original state arrow, normalized by Cartesian factorization. -/
@[simp] theorem ofIso_stateIso_hom (e : X ≅ Y) :
    (ofIso e).stateIso.hom = e.hom.fiber := by
  letI := verticalIso_hom_lift e
  apply HasFibers.Fib.hom_ext (p := Pseudofunctor.CoGrothendieck.forget F)
  change (HasFibers.ι (p := Pseudofunctor.CoGrothendieck.forget F) X.base).map
      (HasFibers.Fib.homMk (p := Pseudofunctor.CoGrothendieck.forget F)
        (S := X.base) (a := X.fiber)
        (b := (F.map e.hom.base.op.toLoc).toFunctor.obj Y.fiber)
        (verticalIso e).hom) =
    (HasFibers.ι (p := Pseudofunctor.CoGrothendieck.forget F) X.base).map e.hom.fiber
  rw [HasFibers.Fib.map_homMk]
  apply (cancel_mono (totalCartesianIso F
    ((Pseudofunctor.CoGrothendieck.forget F).mapIso e) Y.fiber).hom).1
  let c := totalCartesianIso F ((Pseudofunctor.CoGrothendieck.forget F).mapIso e) Y.fiber
  change (e.hom ≫ c.inv) ≫ c.hom =
    (Pseudofunctor.CoGrothendieck.ι F X.base).map e.hom.fiber ≫ c.hom
  rw [Category.assoc, c.inv_hom_id]
  exact (Category.comp_id e.hom).trans (total_hom_factorization F e.hom).symm

/-- The original independent data are determined by their entire total arrow. -/
theorem toHom_injective : Function.Injective (toHom (F := F) (X := X) (Y := Y)) := by
  intro d d' h
  cases d with
  | mk a α =>
    cases d' with
    | mk b β =>
      have hab : a = b := Iso.ext (congrArg (fun f : X ⟶ Y => f.base) h)
      subst b
      have hs : α.hom = β.hom := by
        simpa [toHom] using Pseudofunctor.CoGrothendieck.Hom.congr h
      have hsIso : α = β := Iso.ext hs
      subst β
      rfl

/-- Reconstructing the recovered data gives the original whole total isomorphism. -/
@[simp] theorem toIso_ofIso (e : X ≅ Y) : (ofIso e).toIso = e := by
  apply Iso.ext
  apply Pseudofunctor.CoGrothendieck.Hom.ext ((ofIso e).toIso.hom) e.hom rfl
  simpa only [eqToHom_refl, Category.comp_id] using ofIso_stateIso_hom e

/-- Recovering a constructed total isomorphism gives both original independent comparisons. -/
@[simp] theorem ofIso_toIso (d : TotalEndpointIso F X Y) : ofIso d.toIso = d := by
  apply toHom_injective
  exact congrArg Iso.hom (toIso_ofIso d.toIso)

end TotalEndpointIso

/-- Setting 7.1's independent endpoint data classify all isomorphisms in the actual total category. -/
def totalEndpointIsoEquiv (X Y : TotalCategory F) : TotalEndpointIso F X Y ≃ (X ≅ Y) where
  toFun := TotalEndpointIso.toIso
  invFun := TotalEndpointIso.ofIso
  left_inv := TotalEndpointIso.ofIso_toIso
  right_inv := TotalEndpointIso.toIso_ofIso

/-- A total arrow is invertible precisely when its theory arrow and original state arrow are. -/
theorem total_isIso_iff {X Y : TotalCategory F} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.base ∧ IsIso f.fiber := by
  constructor
  · intro hf
    letI := hf
    have hb : IsIso f.base := by
      change IsIso ((Pseudofunctor.CoGrothendieck.forget F).map f)
      infer_instance
    have hs : IsIso (TotalEndpointIso.ofIso (asIso f)).stateIso.hom := inferInstance
    rw [TotalEndpointIso.ofIso_stateIso_hom] at hs
    exact ⟨hb, hs⟩
  · rintro ⟨hb, hs⟩
    letI := hb
    letI := hs
    let d : TotalEndpointIso F X Y := ⟨asIso f.base, asIso f.fiber⟩
    have hd : d.toIso.hom = f := rfl
    rw [← hd]
    infer_instance

end SHIGURE.SemanticChanges
