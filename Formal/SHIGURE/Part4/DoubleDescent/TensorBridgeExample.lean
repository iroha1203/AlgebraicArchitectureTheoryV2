import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.TensorDeclExample

/-! # A partial constant on the full selected signature of the integer example -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort inclusion retained)
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}

namespace Example
open TensorDecl.Example (presentation unit)
open TensorMono.Example

/-- All named fields of the example of Section 10.1. -/
abbrev context := DeclarationContext.full presentation

/-- The actual structure sheaf as sole carrier. -/
def base : QuasiCoherentSchemeTensorStructure (Spec (CommRingCat.of ℤ)) (signature context) :=
  ⟨⟨fun _ => line, (fun t => nomatch t.val), (fun q => nomatch q.val)⟩, fun _ => unit.property⟩

/-- The same total domain with a chosen partial constant. -/
def model (v : line ⟶ line) : Whole (Spec (CommRingCat.of ℤ)) context :=
  TensorDomains.ofDomains base (fun _ => line) (fun _ => unit.property)
    (fun d => match d with
      | .inl _ => 𝟙 line
      | .inr _ => 𝟙 line)
    (fun _ => v) (fun d => by cases d <;> exact mono_contrast.1)

/-- The read-back sends both constants to their actual values. -/
theorem read_value (v : line ⟶ line) :
    ((decompose (model v)).value (.partialOp ()) (Set.mem_univ _)).value = v := by
  change TensorDomains.value (model v).obj ⟨(), Set.mem_univ _⟩ = v
  unfold model
  exact TensorDomains.ofDomains_value _ _ _ _ _ _ _

/-- In particular the read-back can distinguish nonzero from zero. -/
theorem contrast :
    ((decompose (model (𝟙 line))).value (.partialOp ()) (Set.mem_univ _)).value = 𝟙 line ∧
    ((decompose (model 0)).value (.partialOp ()) (Set.mem_univ _)).value ≠ 𝟙 line :=
  ⟨read_value _, fun h => nonzero (h.symm.trans (read_value _))⟩

/-- Read the given two models back after realizing them on the whole signature. -/
def round (v : line ⟶ line) :
    decompose (realize (TensorDecl.Example.data v)) ≅ TensorDecl.Example.data v :=
  eqToIso (decompose_realize _)

/-- Recover the actual noninvertible map of the declaration example in
the coefficient presentation. -/
def collapse : realize (TensorDecl.Example.data (𝟙 line)) ⟶ realize (TensorDecl.Example.data 0) :=
  (homEquiv _ _).symm
    ((round (𝟙 line)).hom ≫ TensorDecl.Example.collapse ≫ (round 0).inv)

/-- Reading the recovered arrow commutes with the identifications of both endpoints. -/
theorem collapse_square :
    (fields _ _).map collapse ≫ (round 0).hom =
    (round (𝟙 line)).hom ≫ TensorDecl.Example.collapse := by
  change homEquiv _ _ ((homEquiv _ _).symm _) ≫ _ = _
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The whole-signature arrow still cannot be inverted. -/
theorem collapse_not_isIso : ¬ IsIso collapse := by
  intro h
  let K : DeclarationCover context := ⟨Unit, fun _ => context, fun _ => le_rfl, fun h => ⟨(), h⟩⟩
  exact (TensorDecl.Example.recovered K).2 (IsIso.of_isIso_fac_left collapse_square.symm)

end Example
end SHIGURE.TensorBridge
