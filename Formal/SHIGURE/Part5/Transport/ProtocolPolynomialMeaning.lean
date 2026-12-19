import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialRules
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModels
import Formal.SHIGURE.Part5.Transport.MarkedProtocolMeaning

/-!
# 構成14.10b　許容記録から線形な意味射へ

## Implementation notes

状態射は許容性が与える全経路での可換式と生の段階で指定した線形性を使う。
比較の同型はそれぞれ順逆の線形性を使って意味圏内で組み立てる。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

variable {d : Bounds V}

/-- 両方向に線形な構造同型。 -/
def Model.iso {A B : Model d O} (e : A.obj ≅ B.obj)
    (l : ∀ i, linearMaps X (e.hom.left.app i))
    (r : ∀ i, linearMaps X (e.inv.left.app i)) : A ≅ B :=
  ⟨⟨e.hom,l⟩,⟨e.inv,r⟩,Model.hom_ext e.hom_inv_id,Model.hom_ext e.inv_hom_id⟩

/-- 許容された主成分の始域。 -/
def source (x : Admitted d O P) : Model d O :=
  ⟨x.obj.main.val.src.model (valid x).src,x.obj.main.typed.src⟩

/-- 許容された主成分の終域。 -/
def target (x : Admitted d O P) : Model d O :=
  ⟨x.obj.main.val.dst.model (valid x).dst,x.obj.main.typed.dst⟩

/-- 生成辺と観測の保存から得た線形な意味射。 -/
def arrow (x : Admitted d O P) : source x ⟶ target x :=
  ⟨x.obj.main.val.arrow (valid x),x.obj.main.typed.state⟩

/-- 印を保つ全ての比較を意味射の比較として読む。 -/
def meaning (d : Bounds V) (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :
    Admitted d O P ⥤ ChangeGroupoid (Model d O) where
  obj x := change _ (arrow x)
  map {x y} f :=
    let a := (main d O P).map f
    ⟨Arrow.isoMk
      (Model.iso (A := source x) (B := source y)
        (State.realizeIso a.val.left (valid x).src (valid y).src) a.src a.srcInv)
      (Model.iso (A := target x) (B := target y)
        (State.realizeIso a.val.right (valid x).dst (valid y).dst) a.dst a.dstInv)
      (Model.hom_ext (Step.arrow_comm a.val (valid x) (valid y)).symm)⟩
  map_id x := by
    apply Core.hom_ext
    apply Arrow.hom_ext <;> apply Model.hom_ext <;> apply Over.OverMorphism.ext <;>
      apply NatTrans.ext <;> funext i
    · exact congrArg (fun t : x.obj.main ⟶ x.obj.main => t.val.left.hom.app i)
        ((main d O P).map_id x)
    · exact congrArg (fun t : x.obj.main ⟶ x.obj.main => t.val.right.hom.app i)
        ((main d O P).map_id x)
  map_comp {x y z} f g := by
    apply Core.hom_ext
    apply Arrow.hom_ext <;> apply Model.hom_ext <;> apply Over.OverMorphism.ext <;>
      apply NatTrans.ext <;> funext i
    · exact congrArg (fun t : x.obj.main ⟶ z.obj.main => t.val.left.hom.app i)
        ((main d O P).map_comp f g)
    · exact congrArg (fun t : x.obj.main ⟶ z.obj.main => t.val.right.hom.app i)
        ((main d O P).map_comp f g)

end SHIGURE.Transport.Execution.Marked.Poly
