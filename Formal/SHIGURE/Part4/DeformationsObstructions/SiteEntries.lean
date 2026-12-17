import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCochains
import Formal.SHIGURE.Part4.DeformationsObstructions.SitePair

/-! # Sections on members as zero cochains in Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})

/-- The local sections before passing to the one-term products. -/
abbrev Entries := ∀ i, M.obj (op (U i).left)

/-- Pull the local section to each one-term product. -/
def encode : Entries (U := U) M →+ Cochains N M 0 where
  toFun x s := M.map (N.proj s 0).left.op (x (s 0))
  map_zero' := by ext s; exact map_zero (M.map _).hom
  map_add' x y := by ext s; exact map_add (M.map _).hom _ _

/-- Recover the sections on the given cover members. -/
def decode (x : Cochains N M 0) : Entries (U := U) M :=
  fun i => M.map (N.single i).inv.left.op (x (fun _ => i))

/-- Recover the exact original sections. -/
theorem decode_encode (x : Entries (U := U) M) : decode N M (encode N M x) = x := by
  funext i
  change M.map (N.single i).inv.left.op (M.map (N.single i).hom.left.op (x i)) = _
  rw [← ConcreteCategory.comp_apply,← M.map_comp,← op_comp,← Over.comp_left,
    Iso.inv_hom_id,Over.id_left,op_id,M.map_id]
  rfl

/-- All tuples of length one are accounted for. -/
theorem encode_decode (x : Cochains N M 0) : encode N M (decode N M x) = x := by
  funext s
  suffices h : ∀ i : I, encode N M (decode N M x) (fun _ => i) = x (fun _ => i) by
    have e : s = fun _ => s 0 := funext fun i => congrArg s (by omega : i = 0)
    rw [e]
    exact h _
  intro i
  change M.map (N.single i).hom.left.op (M.map (N.single i).inv.left.op (x (fun _ => i))) = _
  rw [← ConcreteCategory.comp_apply,← M.map_comp,← op_comp,← Over.comp_left,
    Iso.hom_inv_id,Over.id_left,op_id,M.map_id]
  rfl

end SHIGURE.SiteCech
