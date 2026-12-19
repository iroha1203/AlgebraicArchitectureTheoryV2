import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModelMap
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialLoop

/-!
# 構成14.10b　多項式実現で一辺を忘れる非可逆な reading

## Implementation notes

整数上の直線で二乗ループを考える。負の恒等を使うと、線形性と観測の保存を
保ったままループの可換式を破れる。制限先で得たこの意味射の持ち上げを調べ、
次数指定を課した意味圏自身で充満性が破れることを示す。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly.Test
open Change.Loop SHIGURE.Transport.Execution.Swap

/-- 構成14.10b の二乗ループを忘れると、新たに負の恒等が意味射となる。 -/
theorem selectModel_not_full : ¬ (selectModel inclusion (bound 2) (obs axis)).Full := by
  intro h
  let A : Model (bound 2) (obs axis) := ⟨model power readZero observed,fits⟩
  let B := (selectModel inclusion (bound 2) (obs axis)).obj A
  let t : B ⟶ B := ⟨((trial minus).keep inclusion).arrow loses_edge.2,fun _ => minus_linear⟩
  obtain ⟨f,hf⟩ := h.map_surjective (X := A) (Y := A) t
  have he : f.val.left.app ((paths inclusion).obj vertex) = minus :=
    congrArg (fun k => k.val.left.app vertex) hf
  have c := f.val.left.naturality loop
  rw [he] at c
  change (action power).map loop ≫ minus = minus ≫ (action power).map loop at c
  rw [show (action power).map loop = power from edge power _] at c
  exact different c

end SHIGURE.Transport.Execution.Marked.Poly.Test
