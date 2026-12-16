import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclArrow
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueTransport

/-! # Conjugation and transfer of a single interpretation -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext.Selected

universe u v w r t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
  {d : Declaration P}

/-- A carrier change for one kind of field, independently of all other declarations. -/
structure Change (F : Field.{u,v,w,t} C d) where
  /-- Interpret the field on the new carriers. -/
  move {X Y : Family C (scope d)} (e : ∀ s h, X s h ≅ Y s h) (a : F.Value X) : F.Value Y
  /-- The original carriers preserve the field in the forward direction. -/
  forward {X Y : Family C (scope d)} (e : ∀ s h, X s h ≅ Y s h) (a : F.Value X) :
    F.Pres a (move e a) (fun s h => (e s h).hom)
  /-- The inverse carriers preserve the field in the reverse direction. -/
  backward {X Y : Family C (scope d)} (e : ∀ s h, X s h ≅ Y s h) (a : F.Value X) :
    F.Pres (move e a) a (fun s h => (e s h).inv)

/-- Assemble the separate changes into the input of the declaration descent theorem. -/
def changes {R : Rules.{u,v,w,t} P C} (m : ∀ d, Change (R d)) : Transport R where
  move d := (m d).move
  forward d := (m d).forward
  backward d := (m d).backward

/-- No additional data are required for the sort names and separate Law tests. -/
def emptyField (C : Type v) [Category.{w} C] (d : Declaration P) : Field.{u,v,w,t} C d :=
  ⟨fun _ => PUnit, fun _ _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- An empty field leaves nothing further to transfer. -/
def emptyChange (C : Type v) [Category.{w} C] (d : Declaration P) :
    Change (emptyField.{u,v,w,t} C d) :=
  ⟨fun _ _ => PUnit.unit, fun _ _ => trivial, fun _ _ => trivial⟩

variable {D : Type r} [Category.{t} D] (d : Declaration P)
  (F G : (SortName (scope d) → C) ⥤ D)

/-- Transfer a map by conjugating it with the two functorial isomorphisms. -/
def arrowChange : Change (arrowField d F G) where
  move e a := F.map (slotsIso e).inv ≫ a ≫ G.map (slotsIso e).hom
  forward e a := by
    exact (Iso.map_hom_inv_id_assoc (slotsIso e) F _).symm
  backward e a := by
    change (F.map (slotsIso e).inv ≫ a ≫ G.map (slotsIso e).hom) ≫ G.map (slotsIso e).inv = _
    rw [Category.assoc, Category.assoc, Iso.map_hom_inv_id, Category.comp_id]
    rfl

end SHIGURE.DeclFields
