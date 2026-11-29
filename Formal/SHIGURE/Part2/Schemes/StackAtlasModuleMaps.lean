import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleDescent

/-! # Equivariant morphisms of original atlas modules and their descent -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u
/-- The scheme-indexed pseudofunctor of quasi-coherent module sheaves supplies the descent and
pullback comparisons below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))}

/-- A genuine equivariant atlas-module map. No maps on all stack tests
or claims about their descent are primitive inputs. -/
structure Hom (A B : StackAtlasModuleAction F x) where
  hom : A.module ⟶ B.module
  comm {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    (Q.map a.op.toLoc).toFunctor.map hom ≫ B.hom a b α =
      A.hom a b α ≫ (Q.map b.op.toLoc).toFunctor.map hom

end StackAtlasModuleAction

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
  (L : StackAtlasLocalLifts F x T) {A B : StackAtlasModuleAction F x}

/-- Equivariance on the atlas produces an actual morphism between the
generated source descent data, retaining the original atlas source maps. -/
def moduleDescentMap (m : StackAtlasModuleAction.Hom A B) :
    L.moduleDescentData A ⟶ L.moduleDescentData B where
  hom i := (Q.map (L.leg i).op.toLoc).toFunctor.map m.hom
  comm _ q i j a b ha hb := by
    rw [L.moduleDescentData_hom B q a b ha hb, L.moduleDescentData_hom A q a b ha hb]
    rw [Q.mapComp'_inv_naturality_assoc]
    rw [← Category.assoc ((Q.map (a ≫ L.leg i).op.toLoc).toFunctor.map m.hom), m.comm]
    simp only [Category.assoc]
    rw [Q.mapComp'_hom_naturality]

/-- Full faithfulness descends an equivariant map of original source
modules, without replacing its source by an image. -/
def descendedMap (m : StackAtlasModuleAction.Hom A B) : L.descendedModule A ⟶ L.descendedModule B :=
  (fppfModuleComparison_fullyFaithful L.cover).preimage
    ((L.descendedModuleComparison A).hom ≫ L.moduleDescentMap m ≫
      (L.descendedModuleComparison B).inv)

/-- The constructed map recovers the actual original source morphism on
every atlas-lifting chart. -/
theorem descendedMap_local (m : StackAtlasModuleAction.Hom A B) (i : L.cover.I₀) :
    (Q.map (L.cover.f i).op.toLoc).toFunctor.map (L.descendedMap m) ≫
        (L.descendedModuleComparison B).hom.hom i =
      (L.descendedModuleComparison A).hom.hom i ≫
        (Q.map (L.leg i).op.toLoc).toFunctor.map m.hom := by
  unfold descendedMap
  change ((fppfModuleComparison L.cover).map
    ((fppfModuleComparison_fullyFaithful L.cover).preimage _)).hom i ≫ _ = _
  rw [(fppfModuleComparison_fullyFaithful L.cover).map_preimage]
  have h := congrArg (fun z => Pseudofunctor.DescentData.Hom.hom z i)
    (L.descendedModuleComparison B).inv_hom_id
  change (L.descendedModuleComparison B).inv.hom i ≫
    (L.descendedModuleComparison B).hom.hom i = 𝟙 _ at h
  change (((L.descendedModuleComparison A).hom.hom i ≫
    (Q.map (L.leg i).op.toLoc).toFunctor.map m.hom) ≫
      (L.descendedModuleComparison B).inv.hom i) ≫
        (L.descendedModuleComparison B).hom.hom i = _
  simp only [Category.assoc, h]
  exact congrArg ((L.descendedModuleComparison A).hom.hom i ≫ ·)
    (Category.comp_id ((Q.map (L.leg i).op.toLoc).toFunctor.map m.hom))

end StackAtlasLocalLifts
namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {A B : StackAtlasModuleAction F x}

/-- The map on every test is the descent of the given original equivariant
atlas-module map, with its entire source preserved. -/
def testMap
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (m : Hom A B) (T : CoGrothendieck F) : A.testModule atlas T ⟶ B.testModule atlas T :=
  (ObjectProperty.ι _).map ((testLifts atlas T).descendedMap m)

end StackAtlasModuleAction
end SHIGURE.SchemeDescent
