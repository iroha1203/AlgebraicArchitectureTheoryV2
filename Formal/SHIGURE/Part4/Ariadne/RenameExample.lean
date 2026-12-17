import Formal.SHIGURE.Part4.Ariadne.RenameData
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # Changing only the specified comparison in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Rename
open CategoryTheory ReferenceExample
universe u
variable {G : Type u} [CommGroup G]

/-- The identity on the two named parallel edges. -/
def sameNames : Names (Quiver.SingleObj Bool) (Quiver.SingleObj Bool) :=
  ⟨Equiv.refl _, fun _ _ => Equiv.refl _⟩

/-- The identity on objects and names extends to the full comparison
of the two model faces exactly when the loop labels agree. -/
theorem same_face (g h : G) :
    carry sameNames (fun _ => Iso.refl (SingleObj.star G)) (faceData (frame g) ()) =
      faceData (frame h) () ↔ g = h := by
  have w : carry sameNames (fun _ => Iso.refl (SingleObj.star G)) (faceData (frame g) ()) =
      faceData (frame g) () := by
    simp only [carry_face, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  rw [w]
  constructor
  · intro e
    have u := congrArg (fun a : FaceData
      (fun _ : Quiver.SingleObj Bool => SingleObj.star G) => (a.2.2.2.2 : G)) e
    exact u
  · rintro rfl
    rfl

/-- A valid comparison of the model with itself. -/
def same (g : G) : Comparison (frame g) (frame g) where
  names := sameNames
  j _ := Iso.refl _
  face := Equiv.refl _
  valid :=
    { original := fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
      base := fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
      compare := fun _ => (same_face g g).mpr rfl }

/-- Even identical operations and reference lifts cannot make the
same identity comparison work across different loop labels. -/
theorem mismatch (g h : G) (hne : g ≠ h) :
    ¬ Compatible (frame g) (frame h) sameNames
      (fun _ => Iso.refl (SingleObj.star G)) (Equiv.refl _) :=
  fun a => hne ((same_face g h).mp (a.compare ()))

end SHIGURE.Ariadne.Rename
