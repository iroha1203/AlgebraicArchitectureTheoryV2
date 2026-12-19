import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitSolutions
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyFailure

/-!
# 構成14.10b　複製実現の制限が充満でない例

## Implementation notes

整数上の二点交換を各片で同じ native 交換により表示する。
元の非可換な定数写像を分裂実現の圏で持ち上げようとすると、同じループで矛盾する。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}}
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ ZariskiSheaf X}
    {U : Over X} {W : Over Y}

namespace Failure
open SHIGURE.Transport.Execution.Swap

/-- 二点の交換ループを定数実現すると各経路に同じ操作を得る。 -/
theorem paths_flip {a b : Paths (Quiver.SingleObj Unit)} (m : a ⟶ b) :
    (Loop.action flip).map m =
      (labels base).map ((Loop.action (↾Bool.not)).map m) := by
  induction m with
  | nil => rfl
  | cons q i ih =>
    change (Loop.action flip).map (q ≫ (Paths.of (Quiver.SingleObj Unit)).map i) =
      (labels base).map ((Loop.action (↾Bool.not)).map (q ≫ (Paths.of (Quiver.SingleObj Unit)).map i))
    rw [Functor.map_comp,Functor.map_comp,Loop.edge,Loop.edge,ih,Functor.map_comp]
    rfl

/-- 二点の交換と定数観測を同じ被覆で表示できる。 -/
theorem split_loop : split _ (Loop.model flip collapse observed) := by
  let N := Loop.model (↾Bool.not) (↾fun _ : Bool => false) rfl
  refine (split_iff_of_iso (A := (models (labels base) (Loop.obs Bool)).obj N) ?_).mp
    (constant_split N)
  refine Over.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) ?_) ?_
  · intro a b m
    exact (Category.comp_id _).trans ((paths_flip m).symm.trans (Category.id_comp _).symm)
  · exact NatTrans.ext (funext fun _ => Category.id_comp _)

/-- 複製実現に対象を制限した後にも、辺の忘却は充満でない。 -/
theorem split_not_full : ¬ (selectSplit inclusion (Loop.obs pair)).Full := by
  intro h
  let A : (split (Loop.obs pair)).FullSubcategory := ⟨_,split_loop⟩
  let P := (Functor.const (ZariskiSheaf base)).obj Unit
  let m := ((Loop.record flip collapse collapse P () observed).keep inclusion).arrow
    (Loop.loses flip collapse collapse P () observed twice different).2
  obtain ⟨t,ht⟩ := h.map_surjective (X := A) (Y := A) (ObjectProperty.homMk m)
  have he : t.hom.left.app ((paths inclusion).obj vertex) = collapse :=
    congrArg (fun k => k.hom.left.app vertex) ht
  have c := t.hom.left.naturality loop
  rw [he] at c
  change (Loop.action flip).map loop ≫ collapse = collapse ≫ (Loop.action flip).map loop at c
  rw [show (Loop.action flip).map loop = flip from Loop.edge flip _] at c
  exact different c

end Failure

end SHIGURE.Transport.Execution.Marked.Change.Copy
