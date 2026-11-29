import Formal.SHIGURE.Part2.Schemes.StackModuleAtlasAction

/-! # Atlas actions and the original structural arrows

The action associated to an original Cartesian module agrees with its
transition along the actual CoGrothendieck structural arrow. The comparison
is derived from the original total module functor and its composition law.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SHIGURE.StackQuantities StackModuleAtlasActionConstruction
universe u

/-- The actual module pseudofunctor underlying the original total module functor. -/
private abbrev structuralModulesPF : StackGeometry.SchemePF.{u} :=
  Scheme.Modules.pseudofunctor.comp Adj.forget₁

/-- Factoring an original structural arrow vertically computes its inverse module transition. -/
private theorem structural_transition_inverse {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    letI := hCart (⟨b, α⟩ : CoGrothendieck.domainCartesianLift x a ⟶ ⟨X,x⟩)
    letI := hCart (CoGrothendieck.cartesianLift x b)
    inv (E.transition (⟨b, α⟩ : CoGrothendieck.domainCartesianLift x a ⟶ ⟨X,x⟩)) =
      fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x)
        (t := (F.map b.op.toLoc).toFunctor.obj x) α ≫ inv (E.transition (CoGrothendieck.cartesianLift x b)) := by
  letI := hCart (⟨b, α⟩ : CoGrothendieck.domainCartesianLift x a ⟶ ⟨X,x⟩)
  letI := hCart (CoGrothendieck.cartesianLift x b)
  let K := totalModuleFunctor E hCart hCoh
  let v := fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x)
        (t := (F.map b.op.toLoc).toFunctor.obj x) α
  let r : CoGrothendieck.domainCartesianLift x a ⟶ (⟨X,x⟩ : CoGrothendieck F) := ⟨b,α⟩
  have hk := congrArg K.map (vertical_cartesianLift F b x α)
  rw [CategoryTheory.Functor.map_comp, ← fiberMap_total E hCart hCoh
    (s := (F.map a.op.toLoc).toFunctor.obj x) (t := (F.map b.op.toLoc).toFunctor.obj x) α] at hk
  have h : K.map r =
      (⟨b, v ≫ inv (E.transition (CoGrothendieck.cartesianLift x b))⟩ :
        (⟨Y, E.module (CoGrothendieck.domainCartesianLift x a)⟩ :
          CoGrothendieck structuralModulesPF) ⟶ ⟨X, E.module ⟨X,x⟩⟩) := by
    calc
      K.map r = (CoGrothendieck.ι structuralModulesPF Y).map v ≫
          K.map (CoGrothendieck.cartesianLift x b) := hk.symm
      _ = _ := by
        change (CoGrothendieck.ι structuralModulesPF Y).map v ≫
          (⟨b, inv (E.transition (CoGrothendieck.cartesianLift x b))⟩ :
            (⟨Y, E.module (CoGrothendieck.domainCartesianLift x b)⟩ :
              CoGrothendieck structuralModulesPF) ⟶ ⟨X, E.module ⟨X,x⟩⟩) = _
        rw [← vertical_cartesianLift structuralModulesPF b (E.module ⟨X,x⟩)
          (inv (E.transition (CoGrothendieck.cartesianLift x b))),
          ← Category.assoc, ← CategoryTheory.Functor.map_comp, vertical_cartesianLift]
  simpa only [eqToHom_refl, Category.comp_id] using CoGrothendieck.Hom.congr h

namespace StackAtlasModuleAction

/-- The associated atlas action followed by the actual structural transition
is the original Cartesian transition along the first chart map. -/
theorem ofModuleOnStackData_hom_transition {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian)
    (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    ((ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α.hom).hom ≫
      E.transition (⟨b, α.hom⟩ : CoGrothendieck.domainCartesianLift x a ⟶
        (⟨X,x⟩ : CoGrothendieck F)) =
      E.transition (CoGrothendieck.cartesianLift x a) := by
  letI := hCart (⟨b, α.hom⟩ : CoGrothendieck.domainCartesianLift x a ⟶ ⟨X,x⟩)
  letI := hCart (CoGrothendieck.cartesianLift x b)
  rw [ofModuleOnStackData_hom_forward]
  change (E.transition (CoGrothendieck.cartesianLift x a) ≫
      fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x)
        (t := (F.map b.op.toLoc).toFunctor.obj x) α.hom ≫ inv (E.transition (CoGrothendieck.cartesianLift x b))) ≫
        E.transition (⟨b, α.hom⟩ : CoGrothendieck.domainCartesianLift x a ⟶ ⟨X,x⟩) = _
  rw [Category.assoc, ← structural_transition_inverse E hCart hCoh x a b α.hom,
    IsIso.inv_hom_id, Category.comp_id]

end StackAtlasModuleAction

end SHIGURE.SchemeDescent
