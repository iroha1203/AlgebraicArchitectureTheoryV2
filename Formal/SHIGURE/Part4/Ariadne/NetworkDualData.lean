import Formal.SHIGURE.Part4.Ariadne.NetworkPublicRead
import Formal.SHIGURE.Part4.Ariadne.DemandMaps

/-! # Global face and edge coordinates for Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (reflect : Bool) (x y : F)
local notation "R" => ops reflect x y
local notation "T" => selection R R
local notation "σ" => scalar R R

/-- The two named faces form a basis of the full relative equation space. -/
def facesLine : Space.G2 F design.P T ≃ₗ[F] F × F where
  toFun w := (line R R p (w.val false), line R R p (w.val true))
  invFun a := ⟨fun i => (line R R p).symm (if (show Bool from i) then a.2 else a.1),
    funext fun i => i.property.elim⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change Bool at i
    cases i <;> exact (line R R p).symm_apply_apply _
  right_inv a := Prod.ext ((line R R p).apply_symm_apply a.1) ((line R R p).apply_symm_apply a.2)
  map_add' a b := Prod.ext (map_add (line R R p) (a.val false) (b.val false))
    (map_add (line R R p) (a.val true) (b.val true))
  map_smul' r a := Prod.ext (map_smul (line R R p) r (a.val false))
    (map_smul (line R R p) r (a.val true))

/-- The retained edge coordinates before imposing either face. -/
def entryAt (w : Space.G1 F design.P T) (n : Name) : F :=
  line R R p (w.val (loop n))

/-- The full matrix for both choices of the repeated operation. -/
theorem full_matrix (w : Space.G1 F design.P T) :
    let a := entryAt reflect x y w
    facesLine reflect x y (Space.globalD1 F σ design.P w) =
      (a .e + a .b, if reflect then a .e - a .b + a .c else a .e + 2 * a .a + a .b + a .c) := by
  intro a
  have h := edge_labels R R cells w.val
  change edgeTest (tables reflect x y) cells
    (arrays R R (fun e : Edge (SingleObj Name) => e.2.1) w.val) = _ at h
  rw [← global_values x y reflect w] at h
  exact Prod.ext ((congrFun h false).symm.trans (first_d reflect x y _ _ _ _))
    ((congrFun h true).symm.trans (second_d reflect x y _ _ _ _))

end SHIGURE.Ariadne.Network
