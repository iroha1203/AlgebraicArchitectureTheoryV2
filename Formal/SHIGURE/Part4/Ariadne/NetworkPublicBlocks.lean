import Formal.SHIGURE.Part4.Ariadne.NetworkPublicRead

/-! # Public and private coordinates of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R

/-- Actual private space, defined before choosing permissions. -/
abbrev Hidden (i : Bool) :=
  Partition.Private F design (Partition.external region {i}) (region i) T

/-- Actual public coordinates, including the candidate c on the second face. -/
abbrev Seen (i : Bool) :=
  Partition.Public F design (Partition.external region {i}) (region i) T

/-- The blocks of the generated chart in the two regions. -/
abbrev blocks (i : Bool) :=
  Blocks.actual F (scalar R R) design (Partition.external region {i}) (region i)
    (diagram true x y) (law true x y)

/-- The local differential in the first region. -/
theorem left_d (a : LocalEdge x y false) :
    faceValue x y (i := false) (Space.d1 F (scalar R R) design.P (region false) a) =
      localValue x y a .e rfl + localValue x y a .b rfl := by
  obtain ⟨w,rfl⟩ := Piece.project_surjective (fun e : Edge (SingleObj Name) => (T).A e.2.1)
    design.P.edges (region false).edges a
  rw [show Piece.project _ _ _ w = LocalKernel.cut1 design.P (region false) T w from rfl,
    local_test, ← global_values x y true w, first_d]
  rfl

/-- In the second region the repeated correction cancels. -/
theorem right_d (a : LocalEdge x y true) :
    faceValue x y (i := true) (Space.d1 F (scalar R R) design.P (region true) a) =
      localValue x y a .e rfl - localValue x y a .b rfl + localValue x y a .c rfl := by
  obtain ⟨w,rfl⟩ := Piece.project_surjective (fun e : Edge (SingleObj Name) => (T).A e.2.1)
    design.P.edges (region true).edges a
  rw [show Piece.project _ _ _ w = LocalKernel.cut1 design.P (region true) T w from rfl,
    local_test, ← global_values x y true w, second_d]
  rfl

end SHIGURE.Ariadne.Network
