import Formal.SHIGURE.Part4.Ariadne.ExposeForward
import Formal.SHIGURE.Part4.Ariadne.PatchCoordinates
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Reading the entire shared piece in Corollary 11.25

## Implementation notes

Index the corrections by all retained edges, including those allowed at
every scope. Index the vertical automorphisms by the vertices themselves
since using edge endpoints alone would omit isolated vertices.
-/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (U : Closed K)

/-- Corollary 11.25 uses the groupoid of readings from Theorem 11.9
to compare actual repairs on the shared closed piece. -/
def readLocal : LocalRepair H L.P U ⥤
    Expose.Reading (∀ e : U.edges, R.A e.val.2.1) (∀ x : U.vertices, Vertical p (X x.val)) where
  obj A := ⟨fun e => A.coord e.val⟩
  map f := f.app
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The retained corrections in `readLocal` recover the operations
and hence the actual repair on the closed piece. -/
theorem readLocal_injective : Function.Injective (readLocal L H U).obj := by
  intro A B h
  have hc := congrArg Expose.Reading.value h
  apply LocalRepair.ext_inside
  intro e
  have he : A.coord e.val = B.coord e.val := congrFun hc e
  rw [← A.adjusted_coord, ← B.adjusted_coord]
  exact congrArg (fun a : R.A e.val.2.1 => R.base e.val ≫ R.act a) he

/-- The vertex labels of `readLocal` determine every component of
a local reidentification, including those acting trivially on edges. -/
instance readLocal_faithful : (readLocal L H U).Faithful where
  map_injective {A B} f g h := by
    change f.app = g.app at h
    exact LocalReident.ext (fun x => congrFun h x)

/-- At every permission set, restricting a global repair and applying
`readLocal` agrees strictly with reading the same edges and vertices
directly by Theorem 11.9. -/
theorem project_readLocal (S : Set L.Candidate) :
    repairInclusion L H (Set.subset_univ S) ⋙ Patch.project H L U ⋙ readLocal L H U =
      Expose.read (fun e : U.edges => e.val) (fun x : U.vertices => x.val) H L S := by
  apply Expose.reading_ext
  · intro A
    exact congrArg Subtype.val (Patch.edge_project U
      ((repairInclusion L H (Set.subset_univ S)).obj A))
  · intro A B f
    rfl

end SHIGURE.Ariadne.Replacement
