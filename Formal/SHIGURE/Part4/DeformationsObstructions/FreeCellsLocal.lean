import Formal.SHIGURE.Part4.DeformationsObstructions.FreeCellsGlobal

/-! # Free coordinates on a piece in Construction 11.2

## Implementation notes

Use the predicate `S` on ambient free cells so that restriction to a
piece keeps the same names in the product. Indexing by all cells of
`U` would give independent values to the prescribed cells in `P ∩ U`.
The equivalence `h` identifies the retained names with membership in
the piece and lets the inverse insert zeros exactly where required.
-/

noncomputable section
namespace SHIGURE.Ariadne.FreeCells
open CategoryTheory Opposite Piece
universe u v w t r
variable {L : Type u} (A : L → Type v) [∀ i, AddCommGroup (A i)]
  (P U : Set L) (S : Index.{u,w} P → Prop)
  (h : ∀ j : Index.{u,w} P, j.down.val ∈ U ↔ S j)

/-- Restore the prescribed zeros to obtain a cochain in the local kernel. -/
private def fillPiece (x : ∀ j : {j // S j}, A j.val.down.val) : Relative A P U := by
  classical
  refine ⟨fun i => if hi : i.val ∉ P then
    x ⟨⟨⟨i.val, hi⟩⟩, (h ⟨⟨i.val, hi⟩⟩).mp i.property⟩ else 0, ?_⟩
  apply (mem_relative A P (U := U) _).mpr
  intro i hi
  exact dif_neg (not_not.mpr hi)

/-- Read the free entries of a relative cochain using the ambient cell names. -/
def onPiece : ULift.{w} (Relative A P U) ≃+ (∀ j : {j // S j}, A j.val.down.val) where
  toFun x j := x.down.val ⟨j.val.down.val, (h j.val).mpr j.property⟩
  invFun x := ⟨fillPiece A P U S h x⟩
  left_inv x := by
    classical
    apply ULift.ext
    apply Subtype.ext
    funext i
    by_cases hi : i.val ∉ P
    · exact dif_pos hi
    · exact (dif_neg hi).trans
        ((mem_relative A P _).mp x.down.property i (not_not.mp hi)).symm
  right_inv x := funext fun j => dif_pos j.val.down.property
  map_add' _ _ := rfl

/-- Under `onPiece` and `ambient`, the projection of Construction 11.2
is the product restriction to the names selected by `S`. -/
theorem project_apply (x : ULift.{w} (Global A P)) (j : {j // S j}) :
    onPiece A P U S h (Four.raised.{w} (project A P U) x) j = ambient A P x j.val := rfl

end SHIGURE.Ariadne.FreeCells
