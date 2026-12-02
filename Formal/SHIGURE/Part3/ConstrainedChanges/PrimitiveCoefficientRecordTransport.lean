import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientDiagramFamily

/-!
# Comparing the coefficient action on raw rule records

The recorded diagram after transport is compared in the new fiber with the
original diagram after applying the coefficient functors. Both paths start
from an untested record. Compatibility with comparisons, identities and
composition refers to the original action on records and the action on
primitive diagrams induced by the structure and carrier functors.
-/

universe b h w c hw hc u v j

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientDiagrams

open CategoryTheory

variable {B : Type b} [Category.{h} B]
  (W : Pseudofunctor (LocallyDiscrete B) Cat.{hw,w})
  (C : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}) (p : FamilyComparison W C)
  {S : RuleShape.{u}} {R : B → RuleData.{u,v} S}
  [∀ a, Groupoid.{j} ((R a).Data S.outputType)]
  (A : RawRuleRecordTransport R)
  (d : ∀ a, (R a).Data S.outputType ⥤ RawDiagram (p.app a))

/-- A change of coefficients on raw records lies over the actual change of primitive diagrams. -/
structure RawDiagramTransport where
  /-- Compare two primitive diagrams in the target fiber of the coefficient arrow. -/
  comparison {a b : B} (f : a ⟶ b) (x : (R a).Data S.outputType) :
    (d b).obj ((A.map f).obj x) ≅ (diagramReindex W C p f).obj ((d a).obj x)
  /-- The square is natural on every comparison of untested decorated records. -/
  naturality {a b : B} (f : a ⟶ b) {x y : (R a).Data S.outputType} (t : x ⟶ y) :
    (d b).map ((A.map f).map t) ≫ (comparison f y).hom =
      (comparison f x).hom ≫ (diagramReindex W C p f).map ((d a).map t)
  /-- The unit of the record action projects to the structure unit through the comparison. -/
  unit (a : B) (x : (R a).Data S.outputType) :
    (comparison (𝟙 a) x).hom ≫ (diagramUnit W C p a).hom.app ((d a).obj x) =
      (d a).map ((A.unit a).hom.app x)
  /-- Pasting two primitive comparisons agrees with the two given composition isomorphisms. -/
  composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : (R a).Data S.outputType) :
    (comparison (f ≫ g) x).hom ≫ (diagramComp W C p f g).hom.app ((d a).obj x) =
      (d c).map ((A.comp f g).hom.app x) ≫ (comparison g ((A.map f).obj x)).hom ≫
        (diagramReindex W C p g).map (comparison f x).hom

namespace RawDiagramTransport

variable {W C p A d} (β : RawDiagramTransport W C p A d)

/-- The source is compared in the new fiber to the actual change of the old source. -/
def sourceIso {a b : B} (f : a ⟶ b) (x : (R a).Data S.outputType) :
    ((d b).obj ((A.map f).obj x)).of.left ≅ (W.map f.toLoc).toFunctor.obj ((d a).obj x).of.left :=
  Comma.leftIso (β.comparison f x).hom.iso

/-- The target is compared in the new fiber to the actual change of the old target. -/
def targetIso {a b : B} (f : a ⟶ b) (x : (R a).Data S.outputType) :
    ((d b).obj ((A.map f).obj x)).of.right ≅ (W.map f.toLoc).toFunctor.obj ((d a).obj x).of.right :=
  Comma.rightIso (β.comparison f x).hom.iso

/-- The coefficient image of the old recorded state commutes with the new state after both
display identifications. This equation already holds on untested records. -/
theorem stateSquare {a b : B} (f : a ⟶ b) (x : (R a).Data S.outputType) :
    (p.app b).map (β.sourceIso f x).hom ≫
        (p.naturality f).hom.app ((d a).obj x).of.left ≫
        (C.map f.toLoc).toFunctor.map ((d a).obj x).of.hom ≫
        (p.naturality f).inv.app ((d a).obj x).of.right =
      ((d b).obj ((A.map f).obj x)).of.hom ≫ (p.app b).map (β.targetIso f x).hom :=
  (β.comparison f x).hom.iso.hom.w

/-- Every original comparison gives source naturality for the coefficient change. -/
theorem source_naturality {a b : B} (f : a ⟶ b) {x y : (R a).Data S.outputType} (t : x ⟶ y) :
    ((d b).map ((A.map f).map t)).iso.hom.left ≫ (β.sourceIso f y).hom =
      (β.sourceIso f x).hom ≫ (W.map f.toLoc).toFunctor.map ((d a).map t).iso.hom.left :=
  congrArg (fun k => k.iso.hom.left) (β.naturality f t)

/-- Every original comparison gives target naturality for the coefficient change. -/
theorem target_naturality {a b : B} (f : a ⟶ b) {x y : (R a).Data S.outputType} (t : x ⟶ y) :
    ((d b).map ((A.map f).map t)).iso.hom.right ≫ (β.targetIso f y).hom =
      (β.targetIso f x).hom ≫ (W.map f.toLoc).toFunctor.map ((d a).map t).iso.hom.right :=
  congrArg (fun k => k.iso.hom.right) (β.naturality f t)

/-- At the source the original record unit projects to the specified structure unit. -/
theorem source_unit (a : B) (x : (R a).Data S.outputType) :
    (β.sourceIso (𝟙 a) x).hom ≫ (W.mapId ⟨a⟩).hom.toNatTrans.app ((d a).obj x).of.left =
      ((d a).map ((A.unit a).hom.app x)).iso.hom.left :=
  congrArg (fun k => k.iso.hom.left) (β.unit a x)

/-- At the target the original record unit projects to the specified structure unit. -/
theorem target_unit (a : B) (x : (R a).Data S.outputType) :
    (β.targetIso (𝟙 a) x).hom ≫ (W.mapId ⟨a⟩).hom.toNatTrans.app ((d a).obj x).of.right =
      ((d a).map ((A.unit a).hom.app x)).iso.hom.right :=
  congrArg (fun k => k.iso.hom.right) (β.unit a x)

/-- The source comparison pastes using the original record and structure compositors. -/
theorem source_composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : (R a).Data S.outputType) :
    (β.sourceIso (f ≫ g) x).hom ≫ (W.mapComp f.toLoc g.toLoc).hom.toNatTrans.app ((d a).obj x).of.left =
      ((d c).map ((A.comp f g).hom.app x)).iso.hom.left ≫
        (β.sourceIso g ((A.map f).obj x)).hom ≫ (W.map g.toLoc).toFunctor.map (β.sourceIso f x).hom :=
  congrArg (fun k => k.iso.hom.left) (β.composition f g x)

/-- The target comparison pastes using the original record and structure compositors. -/
theorem target_composition {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : (R a).Data S.outputType) :
    (β.targetIso (f ≫ g) x).hom ≫ (W.mapComp f.toLoc g.toLoc).hom.toNatTrans.app ((d a).obj x).of.right =
      ((d c).map ((A.comp f g).hom.app x)).iso.hom.right ≫
        (β.targetIso g ((A.map f).obj x)).hom ≫ (W.map g.toLoc).toFunctor.map (β.targetIso f x).hom :=
  congrArg (fun k => k.iso.hom.right) (β.composition f g x)

end RawDiagramTransport

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientDiagrams
