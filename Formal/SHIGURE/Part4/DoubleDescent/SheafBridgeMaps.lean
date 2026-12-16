import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgeTests
import Formal.SHIGURE.Part4.DoubleDescent.SheafBridgePartial

/-! # Every structure map is carried by the very same arrows of sheaves -/

noncomputable section
namespace SHIGURE.SheafBridge
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

/-- At a partial symbol one square controls both the domain and the value. -/
theorem partial_test (A C : LocalData B U) (m : Maps A.carrier C.carrier) (p : Partial U) :
    (rules B P (.partialOp p.val)).Pres (X := cut (inside p.property) A.carrier)
      (Y := cut (inside p.property) C.carrier)
      (A.value _ p.property) (C.value _ p.property)
      (fun s k => m s (inside p.property k)) ↔
      Pass (fullPartial A p) (fullPartial C p) (sheafTupleMap (slotsMap m) _)
        (slotsMap m ((signature U).partialArity p).output) :=
  partial_iff _ _ _ _
    (natural (includeSort (inside p.property)) (slotsMap m)
      (congrArg Arity.inputs ((inclusion (inside p.property)).partialArity ⟨p.val, retained _⟩)))
    (A.value _ p.property) (C.value _ p.property) (slotsMap m ((signature U).partialArity p).output)

variable {A C : LocalData B U}

/-- Every arrow between the declaration presentations preserves the whole structure. -/
def onMaps (m : A ⟶ C) : realize A ⟶ realize C where
  onSort := slotsMap m.app
  preservesTotal f := (total_iff A C m.app f).mp (m.pres _ f.property)
  preservesRelation r := (relation_iff A C m.app r).mp (m.pres _ r.property)
  preservesDomain p := ((partial_test A C m.app p).mp (m.pres _ p.property)).choose
  preservesPartial p := ((partial_test A C m.app p).mp (m.pres _ p.property)).choose_spec
  preservesQuantity q := (quantity_iff A C m.app q).mp (m.pres _ q.property)

/-- All arrows of Chapter 4 induce preservation in each declaration scope. -/
def readMap (m : realize A ⟶ realize C) : A ⟶ C where
  app s h := m.onSort ⟨s, h⟩
  pres d h := by
    let f : Maps A.carrier C.carrier := fun s k => m.onSort ⟨s, k⟩
    cases d with
    | total a => exact (total_iff A C f ⟨a, h⟩).mpr (m.preservesTotal ⟨a, h⟩)
    | relation r => exact (relation_iff A C f ⟨r, h⟩).mpr (m.preservesRelation ⟨r, h⟩)
    | partialOp p =>
      exact (partial_test A C f ⟨p, h⟩).mpr
        ⟨m.preservesDomain ⟨p, h⟩, m.preservesPartial ⟨p, h⟩⟩
    | quantity q => exact (quantity_iff A C f ⟨q, h⟩).mpr (m.preservesQuantity ⟨q, h⟩)
    | sort _ => trivial
    | law _ => trivial

/-- Preservation in the two presentations agrees on every morphism. -/
def homEquiv (A C : LocalData B U) : (A ⟶ C) ≃ (realize A ⟶ realize C) where
  toFun := onMaps
  invFun := readMap
  left_inv _ := DeclFields.hom_ext fun _ _ => rfl
  right_inv _ := SheafStructure.Hom.ext (funext fun _ => rfl)

end SHIGURE.SheafBridge
