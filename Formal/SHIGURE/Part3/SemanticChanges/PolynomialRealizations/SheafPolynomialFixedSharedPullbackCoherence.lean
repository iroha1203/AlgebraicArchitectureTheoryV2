import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedDatumCarrierTransport

/-! # Forward coherence of the native shared polynomial pullback -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {W X Y Z : Scheme.{u}} (data : SharedModels X K)

/-- Carry the shared signature's absence of relations to its theory for the pullback identity in
Proposition 7.9(4). -/
local instance sharedCoherenceEmptyTheoryRelIsEmpty : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- Use the lack of shared partial operations to form iterated polynomial pullbacks in Proposition
7.9(4). -/
local instance sharedCoherenceEmptyTheoryPartialIsEmpty : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- The native shared identity compares the whole datum at an arbitrary pulled scheme. -/
theorem sharedPullback_atId (p : Y ⟶ X) :
    (SharedModels.pullbackComp p (𝟙 Y)).hom.app data ≫
        eqToHom (congrArg (fun a => (SharedModels.pullback a).obj data) (Category.id_comp p)) =
      (SharedModels.pullbackId Y).hom.app ((SharedModels.pullback p).obj data) := by
  apply SharedModels.hom_ext
  intro s
  let c := (SharedModels.pullbackComp p (𝟙 Y)).hom.app data
  let t := eqToHom (congrArg (fun a => (SharedModels.pullback a).obj data) (Category.id_comp p))
  refine (rootedSharedCompOnSort c t s).trans ?_
  refine (congrArg₂ (· ≫ ·) (SharedModels.pullbackComp_hom_onSort p (𝟙 Y) data s)
    (sharedPullbackCastOnSort data (Category.id_comp p) s)).trans ?_
  exact modulePullback_atId_hom p (data.str.carrier s)

/-- Forward composition of three pullbacks is native associativity on the whole shared datum. -/
private theorem sharedPullback_assoc (p : Y ⟶ X) (f : Z ⟶ Y) (g : W ⟶ Z) :
    (SharedModels.pullback g).map ((SharedModels.pullbackComp p f).hom.app data) ≫
        (SharedModels.pullbackComp (f ≫ p) g).hom.app data =
      (SharedModels.pullbackComp f g).hom.app ((SharedModels.pullback p).obj data) ≫
        (SharedModels.pullbackComp p (g ≫ f)).hom.app data ≫
          eqToHom (congrArg (fun a => (SharedModels.pullback a).obj data) (Category.assoc g f p)) := by
  apply SharedModels.hom_ext
  intro s
  let F := Scheme.Modules.pullback g
  let c₁ := (SharedModels.pullbackComp p f).hom.app data
  let c₂ := (SharedModels.pullbackComp (f ≫ p) g).hom.app data
  let c₃ := (SharedModels.pullbackComp f g).hom.app ((SharedModels.pullback p).obj data)
  let c₄ := (SharedModels.pullbackComp p (g ≫ f)).hom.app data
  let t := eqToHom (congrArg (fun a => (SharedModels.pullback a).obj data) (Category.assoc g f p))
  refine (rootedSharedCompOnSort ((SharedModels.pullback g).map c₁) c₂ s).trans ?_
  refine (congrArg₂ (· ≫ ·)
      ((SharedModels.pullback_map_onSort g c₁ s).trans
        (congrArg F.map (SharedModels.pullbackComp_hom_onSort p f data s)))
      (SharedModels.pullbackComp_hom_onSort (f ≫ p) g data s)).trans ?_
  refine (modulePullback_assoc_hom g f p (data.str.carrier s)).trans ?_
  exact ((rootedSharedCompOnSort c₃ (c₄ ≫ t) s).trans
    (congrArg₂ (· ≫ ·)
      (SharedModels.pullbackComp_hom_onSort f g ((SharedModels.pullback p).obj data) s)
      ((rootedSharedCompOnSort c₄ t s).trans
        (congrArg₂ (· ≫ ·) (SharedModels.pullbackComp_hom_onSort p (g ≫ f) data s)
          (sharedPullbackCastOnSort data (Category.assoc g f p) s))))).symm

/-- Comparing the two original pullback triangles gives the same whole shared map. -/
theorem sharedTrianglePasting (p : Y ⟶ X) (f : Z ⟶ Y) (g : W ⟶ Z)
    (q : Z ⟶ X) (r : W ⟶ X) (hf : f ≫ p = q) (hg : g ≫ q = r)
    (hfg : (g ≫ f) ≫ p = r) :
    let P := fun {V : Scheme.{u}} (a : V ⟶ X) => (SharedModels.pullback a).obj data
    (SharedModels.pullback g).map ((SharedModels.pullbackComp p f).hom.app data ≫
        eqToHom (congrArg (fun a => P a) hf)) ≫
      ((SharedModels.pullbackComp q g).hom.app data ≫ eqToHom (congrArg (fun a => P a) hg)) =
      (SharedModels.pullbackComp f g).hom.app (P p) ≫
        (SharedModels.pullbackComp p (g ≫ f)).hom.app data ≫
          eqToHom (congrArg (fun a => P a) hfg) := by
  cases hf
  cases hg
  simpa only [eqToHom_refl, Category.comp_id] using sharedPullback_assoc data p f g

end SHIGURE.PolynomialRealizations.FixedShared
