import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeTotal
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeDomain

/-! # All preserving linear arrows in the two presentations -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort inclusion retained)
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

variable {A B : Whole S U}

/-- Read a family of maps on the original sorts of the expanded structure. -/
abbrev maps (f : TensorDomains.LinearArrow A B) :
    Maps (decompose A).carrier (decompose B).carrier :=
  fun s h => ObjectProperty.homMk (f.base.hom.onSort ⟨s, h⟩)

/-- Every linear arrow, including its effect on domains, gives a declaration map. -/
def readLinear (f : TensorDomains.LinearArrow A B) : decompose A ⟶ decompose B where
  app := maps f
  pres d h := by
    cases d with
    | sort _ => trivial
    | law _ => trivial
    | total t =>
      exact (total_iff (A := A) (B := B) (maps f) ⟨t, h⟩).mpr
        (f.base.hom.preservesTotal _)
    | quantity q =>
      exact (quantity_iff (A := A) (B := B) (maps f) ⟨q, h⟩).mpr
        (f.base.hom.preservesQuantity _)
    | relation r =>
      exact (relation_iff (A := A) (B := B) (maps f) ⟨r, h⟩).mpr
        ⟨f.onDomain _, f.comm _⟩
    | partialOp p =>
      exact (partial_iff (A := A) (B := B) (maps f) ⟨p, h⟩).mpr
        ⟨f.onDomain _, f.comm _, f.preserves _⟩

/-- Recover a map on each domain with both required squares. -/
def writeLinear (m : decompose A ⟶ decompose B) : TensorDomains.LinearArrow A B := by
  have hr := fun r : Rel U => (relation_iff (A := A) (B := B) m.app r).mp
    (m.pres _ r.property)
  have hp := fun p : Partial U => (partial_iff (A := A) (B := B) m.app p).mp
    (m.pres _ p.property)
  choose fr er using hr
  choose fp ep vp using hp
  exact {
    base := ObjectProperty.homMk {
      onSort := fun s => (m.app s.val s.property).hom
      preservesTotal := fun t => (total_iff (A := A) (B := B) m.app t).mp (m.pres _ t.property)
      preservesQuantity := fun q =>
        (quantity_iff (A := A) (B := B) m.app q).mp (m.pres _ q.property) }
    onDomain := fun d => match d with
      | .inl r => fr r
      | .inr p => fp p
    comm := fun d => by
      cases d with
      | inl r => exact er r
      | inr p => exact ep p
    preserves := vp }

/-- The two conversions are inverse because the domain factors are unique. -/
def linearEquiv (A B : Whole S U) :
    TensorDomains.LinearArrow A B ≃ (decompose A ⟶ decompose B) where
  toFun := readLinear
  invFun := writeLinear
  left_inv _ := TensorDomains.LinearArrow.ext rfl
  right_inv _ := DeclFields.hom_ext fun _ _ => rfl

/-- All morphisms of the coefficient category correspond to precisely
the carrier families preserving each declared field. -/
def homEquiv (A B : Whole S U) : (A ⟶ B) ≃ (decompose A ⟶ decompose B) :=
  (TensorDomains.homEquiv A B).trans (linearEquiv A B)

end SHIGURE.TensorBridge
