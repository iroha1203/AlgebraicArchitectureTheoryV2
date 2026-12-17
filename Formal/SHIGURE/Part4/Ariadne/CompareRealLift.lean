import Formal.SHIGURE.Part4.Ariadne.TowerNativeMap
import Formal.SHIGURE.Part4.Ariadne.FiberInputMap

/-! # Lifting a repair groupoid along the canonical universe change -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open TowerMap
universe v

/-- The original correction and the lifted correction carry the same equation. -/
def liftedObjects (C : CochainComplex Ab.{u} ℕ) (δ : C.X 2) :
    Object C δ ≃ Object (enlarge.{u,v} C) (ULift.up δ) where
  toFun a := ⟨ULift.up a.value, congrArg ULift.up a.law⟩
  invFun a := ⟨a.value.down, congrArg ULift.down a.law⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A reidentification lifts with precisely the same label. -/
def liftedArrows (a b : Object C δ) :
    (a ⟶ b) ≃ (liftedObjects.{u,v} C δ a ⟶ liftedObjects.{u,v} C δ b) where
  toFun f := ⟨ULift.up f.label, congrArg ULift.up f.target⟩
  invFun f := ⟨f.label.down, congrArg ULift.down f.target⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Use these bijections as a functor for comparisons across universes. -/
def liftFunctor (C : CochainComplex Ab.{u} ℕ) (δ : C.X 2) :
    Object C δ ⥤ Object (enlarge.{u,v} C) (ULift.up δ) where
  obj := liftedObjects C δ
  map {a b} := liftedArrows a b
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical universe lift preserves the full groupoid. -/
theorem lift_equivalence (C : CochainComplex Ab.{u} ℕ) (δ : C.X 2) :
    (liftFunctor.{u,v} C δ).IsEquivalence where
  full := ⟨fun {a b} => (liftedArrows.{u,v} a b).surjective⟩
  faithful := ⟨fun {a b} => (liftedArrows.{u,v} a b).injective⟩
  essSurj := ⟨fun a => ⟨(liftedObjects C δ).symm a,
    ⟨eqToIso ((liftedObjects C δ).apply_symm_apply a)⟩⟩⟩

end SHIGURE.Ariadne.Recovery
