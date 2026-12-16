import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # A projection which detects incompatible paths in Setting 11.1

## Implementation notes

Use identity projections so that vertical automorphisms cannot hide a
discrepancy. Change just one of the two named edges. All original arrows
are still isomorphisms, hence the strong hypotheses hold.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory
universe u
variable {G : Type u} [CommGroup G]

/-- Let the edge named true act by the chosen group element. -/
def named (g : G) : Operations (fun _ : Quiver.SingleObj Bool => SingleObj.star G) :=
  fun e => if (e.2.2 : Bool) then g else (1 : G)

/-- All edges and their reference lifts are valid even when no face
comparison exists. -/
def visible (g : G) :
    Selection (𝟭 (SingleObj G)) (𝟭 _) (fun _ : Quiver.SingleObj Bool => SingleObj.star G) where
  original := named g
  strong _ := by unfold Strong; infer_instance
  projected _ := by unfold Strong; infer_instance
  core _ := 1
  lift _ := 1
  over _ := map_one _
  comm _ := ⟨⟨fun a b => arrow_injective (@mul_comm G _ (arrow a) (arrow b))⟩⟩

/-- Under identity projections the two paths retain their distinct values. -/
theorem visible_path (g : G) (b : Bool) :
    (visible g).path (CellExample.loop b) = (if b then g else (1 : G)) := by
  rw [Selection.path, CellExample.loop, Operations.path_edge, Selection.base]
  exact Category.comp_id _

/-- No choice of comparison can align the two projected paths. -/
theorem rejected (g : G) (hg : g ≠ 1) : ¬ Nonempty (Frame CellExample.cells (visible g)) := by
  rintro ⟨H⟩
  have h := H.aligns ()
  change (visible g).path (CellExample.loop false) ≫ arrow (H.compare ()) =
    (visible g).path (CellExample.loop true) at h
  have hu : arrow (H.compare ()) = 𝟙 _ := map_arrow (H.compare ())
  rw [hu, Category.comp_id, visible_path, visible_path] at h
  exact hg h.symm

/-- A prescribed nonidentity core and an identity lift cannot be part of
the same selection, even when the core is vertical over the constant functor. -/
theorem incompatible_lift (g : G) (hg : g ≠ 1) (e : Edge (Quiver.SingleObj Bool)) :
    ¬ ∃ R : Selection (𝟭 (SingleObj G)) (p G)
        (fun _ : Quiver.SingleObj Bool => SingleObj.star G),
      R.core e = (selection G).vertical (coordinate e.2.1 g) ∧ R.lift e = 1 := by
  rintro ⟨R, hc, hl⟩
  have h := R.over e
  rw [hl, map_one, hc] at h
  exact hg (congrArg arrow h.symm)

end SHIGURE.Ariadne.ReferenceExample
