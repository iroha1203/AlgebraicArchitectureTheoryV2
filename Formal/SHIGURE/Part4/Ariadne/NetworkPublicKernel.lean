import Formal.SHIGURE.Part4.Ariadne.NetworkPublicBlocks

/-! # The free internal parameter of region V in Example 11.14

## Implementation notes

Inserting the tuple (0,h,0,0) identifies the parameter in the repair table.
A dimension count alone would leave the choice of coordinate unspecified.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- Removing the shared edges leaves only the repeated reflection in V. -/
theorem hidden_support (d : Edge (SingleObj Name)) :
    d ∈ Partition.internalEdges design (Partition.external region {true}) ↔ name d = .a := by
  change d ∈ design.always ∧ ¬ d ∈ Partition.external region {true} ↔ _
  rw [always, outside_region]
  change (name d = .e ∨ name d = .a) ∧ ¬ present false (name d) = true ↔ _
  cases name d <;> simp [present]

variable (x y : F)
local notation "R" => ops true x y
local notation "T" => selection R R

/-- Insert any translation at a while retaining the two fixed operations. -/
def hiddenVector (h : F) : Hidden x y true := by
  let w : Piece.Values (fun e : Edge (SingleObj Name) => (T).A e.2.1) (region true).edges :=
    fun d => (label R R d.val.2.1).symm (values 0 h 0 0 d.val)
  refine ⟨⟨w, ?_⟩, ?_⟩
  · refine (Piece.mem_relative (fun e : Edge (SingleObj Name) => (T).A e.2.1)
      design.P.edges (U := (region true).edges) w).mpr fun d hd => ?_
    dsimp only [w]
    rw [values_fixed 0 h 0 0 d.val hd, map_zero]
  · intro d hd
    have hn := mt (hidden_support d.val).mpr hd
    have hz : values 0 h 0 0 d.val = 0 := by
      unfold values
      cases he : name d.val <;> first | rfl | exact (hn he).elim
    change (label R R d.val.2.1).symm (values 0 h 0 0 d.val) = 0
    rw [hz, map_zero]

/-- The private coordinate of V is precisely the free scalar h of Example 11.14. -/
def hiddenLine : Hidden x y true ≃ₗ[F] F where
  toFun a := localValue x y a.val .a rfl
  invFun := hiddenVector x y
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext d
    by_cases hd : d.val ∈ Partition.internalEdges design (Partition.external region {true})
    · have eq : d = ⟨loop .a, rfl⟩ :=
        Subtype.ext ((loop_name d.val).symm.trans (congrArg loop ((hidden_support _).mp hd)))
      subst d
      exact (label R R p).symm_apply_apply (a.val.val ⟨loop .a, rfl⟩)
    · exact ((hiddenVector x y (localValue x y a.val .a rfl)).property d hd).trans
        (a.property d hd).symm
  right_inv h := (label R R p).apply_symm_apply h
  map_add' a b := map_add (line R R p) (a.val.val ⟨loop .a, rfl⟩) (b.val.val ⟨loop .a, rfl⟩)
  map_smul' r a := map_smul (line R R p) r (a.val.val ⟨loop .a, rfl⟩)

/-- Reading the private parameter uses the original edge label. -/
theorem hidden_line_apply (a : Hidden x y true) :
    hiddenLine x y a = localValue x y a.val .a rfl := rfl

end SHIGURE.Ariadne.Network
