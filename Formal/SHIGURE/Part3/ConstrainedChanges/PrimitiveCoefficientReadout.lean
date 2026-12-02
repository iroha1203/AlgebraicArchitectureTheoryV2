import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveAdmissibleRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientDiagrams

/-!
# Reading primitive changes in a fixed coefficient fiber

The two endpoint presentations land in one ambient category of structures.
Their written Laws select its full subcategory of models. A primitive
preservation proof lifts the recorded carrier arrow at lawful endpoints.
Faithfulness lifts the commuting squares of the original decorated records.
-/

open CategoryTheory
open SHIGURE.SemanticChanges

universe k l w c hk hl hw hc j hj

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientReadout

open PrimitiveRecords PrimitiveCoefficientDiagrams

variable {K : Type k} {L : Type l} {W : Type w} {C : Type c}
  [Category.{hk} K] [Category.{hl} L] [Category.{hw} W] [Category.{hc} C]
  (s : K ⥤ W) (t : L ⥤ W) (p : W ⥤ C)

/-- Put both presentations into the ambient category while retaining the given carrier arrow. -/
def ambientDiagram : Comma (s ⋙ p) (t ⋙ p) ⥤ Comma p p where
  obj x := ⟨s.obj x.left, t.obj x.right, x.hom⟩
  map g := ⟨s.map g.left, t.map g.right, g.w⟩
  map_id x := by apply Comma.hom_ext <;> simp
  map_comp f g := by apply Comma.hom_ext <;> simp

variable (J : Decorations.{_,_,_,_,_,_,j,hj} (s ⋙ p) (t ⋙ p))

/-- Read the ambient primitive square of each possibly unlawful decorated record. -/
def rawDiagram : Raw J ⥤ RawDiagram p :=
  rawBase J ⋙ (ambientDiagram s t p).core

/-- The ambient raw diagram has the state of the original record. -/
theorem rawDiagram_state (x : Raw J) : ((rawDiagram s t p J).obj x).of.hom = state J x := rfl

variable (law : ObjectProperty W) (pres extra : Raw J → Prop)

/-- Test both actual ambient endpoints, preservation of the state, and the chosen extra condition. -/
def tests : Tests J where
  srcLaw x := law (s.obj x)
  tgtLaw y := law (t.obj y)
  preserves := pres
  extra := extra

/-- Restrict both raw endpoint projections to the full subcategory selected by their written Laws. -/
def endpoints : LawfulEndpoints (tests s t p J law pres extra) (law.ι ⋙ p) where
  src := law.lift ((Q (tests s t p J law pres extra)).ι ⋙ left J ⋙ s) (fun x => x.property.1)
  tgt := law.lift ((Q (tests s t p J law pres extra)).ι ⋙ right J ⋙ t) (fun x => x.property.2.1)
  srcCarrier := Iso.refl _
  tgtCarrier := Iso.refl _

/-- The endpoint display comparisons leave the state of this same record unchanged. -/
theorem carrierState_eq (x : Adm (tests s t p J law pres extra)) :
    (carrierState (endpoints s t p J law pres extra)).app x = state J x.obj := by
  change 𝟙 _ ≫ state J x.obj ≫ 𝟙 _ = _
  simp

/-- The mode's pointwise primitive lifting criterion at lawful endpoints.
The extra condition does not enter the construction of the structure morphism. -/
abbrev PointwiseLift :=
  ∀ (x : Raw J), law (s.obj ((left J).obj x)) → law (t.obj ((right J).obj x)) → pres x →
    { g : s.obj ((left J).obj x) ⟶ t.obj ((right J).obj x) // p.map g = state J x }

variable (lift : PointwiseLift s t p J law pres)

/-- The structure morphism from the primitive lift gives a morphism of the two lawful endpoints. -/
def modelState (x : Adm (tests s t p J law pres extra)) :
    (endpoints s t p J law pres extra).src.obj x ⟶ (endpoints s t p J law pres extra).tgt.obj x :=
  ObjectProperty.homMk (lift x.obj x.property.1 x.property.2.1 x.property.2.2.1).val

/-- Forgetting the lifted morphism recovers precisely the record's own carrier arrow. -/
theorem modelState_display (x : Adm (tests s t p J law pres extra)) :
    (law.ι ⋙ p).map (modelState s t p J law pres extra lift x) = state J x.obj :=
  (lift x.obj x.property.1 x.property.2.1 x.property.2.2.1).property

variable [p.Faithful]

/-- The primitive lift is uniquely determined by its displayed state even when it is noninvertible. -/
theorem modelState_unique (x : Adm (tests s t p J law pres extra))
    (g : (endpoints s t p J law pres extra).src.obj x ⟶ (endpoints s t p J law pres extra).tgt.obj x)
    (hg : (law.ι ⋙ p).map g = state J x.obj) : g = modelState s t p J law pres extra lift x :=
  (law.ι ⋙ p).map_injective (hg.trans (modelState_display s t p J law pres extra lift x).symm)

/-- A preserving state and each of its raw comparisons give a change in the lawful model category. -/
noncomputable def changes : Adm (tests s t p J law pres extra) ⥤ ChangeGroupoid law.FullSubcategory :=
  realChangeFunctor (endpoints s t p J law pres extra) (modelState s t p J law pres extra lift)
    (fun x => (modelState_display s t p J law pres extra lift x).trans
      (carrierState_eq s t p J law pres extra x).symm)

/-- The change read from this record has its original, independently tested carrier state. -/
theorem changes_state (x : Adm (tests s t p J law pres extra)) :
    (law.ι ⋙ p).map (((changes s t p J law pres extra lift).obj x).of.hom) =
      ((rawDiagram s t p J).obj x.obj).of.hom :=
  modelState_display s t p J law pres extra lift x

/-- Every admitted comparison retains the original source map in the ambient diagram. -/
theorem changes_left {x y : Adm (tests s t p J law pres extra)} (g : x ⟶ y) :
    law.ι.map (((changes s t p J law pres extra lift).map g).iso.hom.left) =
      ((rawDiagram s t p J).map g.hom).iso.hom.left := rfl

/-- Every admitted comparison retains the original target map in the ambient diagram. -/
theorem changes_right {x y : Adm (tests s t p J law pres extra)} (g : x ⟶ y) :
    law.ι.map (((changes s t p J law pres extra lift).map g).iso.hom.right) =
      ((rawDiagram s t p J).map g.hom).iso.hom.right := rfl

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientReadout
