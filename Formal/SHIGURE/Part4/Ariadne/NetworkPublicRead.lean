import Formal.SHIGURE.Part4.Ariadne.NetworkPublicData
import Formal.SHIGURE.Part4.Ariadne.SectionsExtension

/-! # Reading a retained face of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R

/-- Relative corrections on a single region. -/
abbrev LocalEdge (i : Bool) := Space.C1 F design.P (region i) T

/-- The corresponding one-face space. -/
abbrev LocalFace (i : Bool) := Space.C2 F design.P (region i) T

/-- Evaluate a local correction at a name occurring in the region. -/
def localValue {i : Bool} (a : LocalEdge x y i) (n : Name)
    (h : loop n ∈ (region i).edges) : F :=
  label R R p (a.val ⟨loop n,h⟩)

/-- A single coordinate determines the relative face vector. -/
def faceValue {i : Bool} (a : LocalFace x y i) : F :=
  label R R p (a.val ⟨i,rfl⟩)

/-- The retained face is the only component, even for zero defect. -/
theorem face_injective (i : Bool) : Function.Injective (faceValue x y (i := i)) := by
  intro a b h
  apply Subtype.ext
  funext f
  rcases f with ⟨f,hf⟩
  change f = i at hf
  subst f
  exact (label R R p).injective h

/-- Reading the relative differential after restriction agrees with
the evaluated global table at the retained face. -/
theorem local_test (i : Bool) (a : design.P.rel1 T) :
    faceValue x y (i := i) (Space.d1 F (scalar R R) design.P (region i)
      (LocalKernel.cut1 design.P (region i) T a)) =
    edgeTest (tables true x y) cells (arrays R R (fun e : Edge (SingleObj Name) => e.2.1) a.val) i := by
  rw [Space.d1_apply, LocalKernel.d1_cut]
  exact (congrFun (edge_labels R R cells a.val) i).symm

/-- Read an arbitrary global relative correction as four free numbers. -/
theorem global_values (reflect : Bool) (a : design.P.rel1
    (selection (ops reflect x y) (ops reflect x y))) :
    let Q := ops reflect x y
    let b := arrays Q Q (fun e : Edge (SingleObj Name) => e.2.1) a.val
    values (b (loop .e)) (b (loop .a)) (b (loop .b)) (b (loop .c)) = b := by
  intro Q b
  apply all_values
  intro d hd
  have hz : a.val d = 0 := congrFun (show design.P.cut1 (selection Q Q) a.val = 0
    from a.property) ⟨d,hd⟩
  exact (congrArg (label Q Q d.2.1) hz).trans (map_zero _)

end SHIGURE.Ariadne.Network
