import Formal.SHIGURE.Part4.DoubleDescent.NativeObjectMatching

/-! # Law preservation and reflection for the assembled model of Theorem 10.3 -/

noncomputable section
namespace SHIGURE.Inclusion.Native
open DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  (A : Data (modelPresheaf P) cover.piece)

/-- On any patch containing the whole support of the Law, truth in the
global structure is exactly truth in the original local structure. -/
theorem global_satisfies_iff (i : cover.Index) (p : Law P.signature)
    (hp : Declaration.lawBody p ⊆ (cover.piece i).declarations) :
    (global cover A).obj.evaluation.satisfies p (fun _ h => cover.subset i (hp h)) ↔
      (pieceModel cover A i).obj.evaluation.satisfies p hp := by
  rw [← (global cover A).obj.restrict_satisfies_iff (cover.subset i) p hp]
  change ((global cover A).restrict (cover.subset i)).obj.evaluation.satisfies p hp ↔ _
  rw [global_piece]
  exact transport_law (pieceModel cover A i) (carrier cover A)
    (fun s hs => (identify cover A s hs).symm) p hp

end SHIGURE.Inclusion.Native
