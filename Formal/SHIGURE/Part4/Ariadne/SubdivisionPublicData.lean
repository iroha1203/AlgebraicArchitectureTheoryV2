import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalSolutions
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearScalars
import Formal.SHIGURE.Part4.Ariadne.PartitionValues

/-! # Named public values on the two pieces of Theorem 11.12

## Implementation notes

Project the local changes of coordinates onto the public subspaces
of (11.9). On an unchanged public edge the masks are the identity.
Only the inverse laws require the edge to be unshared.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
open Partition
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (L : Layout K) (h : e ∈ L.always) (O : Set (Edge V)) (U : Closed K)
  (out : e ∈ U.edges → e ∉ O)

/-- The public projection of the folded local edge array. -/
def readOld (z : Public k (layout e L) (project e ⁻¹' O) (part e U) F.selection) : Public k L O U R :=
  (split k L O U R (F.foldLocal L h U z.val)).2

/-- For the opposite projection choose zero first correction. -/
def readNew (z : Public k L O U R) : Public k (layout e L) (project e ⁻¹' O) (part e U) F.selection :=
  (split k (layout e L) (project e ⁻¹' O) (part e U) F.selection
    (F.unfoldLocal L h U z.val 0)).2

/-- Contraction reads the same public edge under its unchanged name. -/
theorem readOld_keep (z : Public k (layout e L) (project e ⁻¹' O) (part e U) F.selection)
    (b : Rest e) (hb : b.val ∈ U.edges) (hp : b.val ∈ publicEdges L O) :
    (F.readOld k L h O U z).val.val ⟨b.val, hb⟩ = z.val.val ⟨keep e b, hb⟩ :=
  (mask_mem k L U R _ (F.foldLocal L h U z.val) ⟨b.val, hb⟩ hp).trans
    (F.fold_keep L h U z.val b hb)

/-- With zero insertion every unchanged public coordinate remains visible. -/
theorem readNew_keep (z : Public k L O U R)
    (b : Rest e) (hb : b.val ∈ U.edges) (hp : b.val ∈ publicEdges L O) :
    (F.readNew k L h O U z).val.val ⟨keep e b, hb⟩ = z.val.val ⟨b.val, hb⟩ :=
  (mask_mem k (layout e L) (part e U) F.selection
    (publicEdges (layout e L) (project e ⁻¹' O)) (F.unfoldLocal L h U z.val 0)
    ⟨keep e b, hb⟩ hp).trans (Piece.extend_mem _ z.val.val hb)

end Factor

end SHIGURE.Ariadne.Subdivision
