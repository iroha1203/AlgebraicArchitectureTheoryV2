import Formal.SHIGURE.Part5.Transport.CopyingPoints
import Formal.SHIGURE.Part5.Transport.Residual
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# 定理14.2　複製した等式の環値残差

## Implementation notes

複製方式の係数変更はテストの制限である。切断の値環は局所定数関数の環
なので、点での評価を環射として翻訳と合成できる。値環自身をさらに
変更する場合は、指定された値 sort に作用する射を用いる。
-/

open AlgebraicGeometry CategoryTheory Opposite
universe u
noncomputable section
namespace SHIGURE.Transport
open Copying

variable {S T : Theory.{u}} (i : Interpretation S T) (M : Model T)
  (q : OrderedEquation S.signature) [r : CommRing (M.obj.carrier (i.onSort q.result))]
  {X : Scheme.{u}} (U : Over X)

local notation "base" => ObjectProperty.FullSubcategory.obj (Interpretation.pullbackModel i M)
local notation "sections" => SheafStructure.sections (constantStructure X base) (op U)
local notation "values" => LocallyConstant U.left (M.obj.carrier (i.onSort q.result))

/-- 翻訳前の残差を切断として計算してから点で評価すると、翻訳後の等式を
その点の入力で評価した残差になる。 -/
theorem copying_residual (z : U.left) (x : q.jointInputs sections) :
    let h := evaluateConstantSections base U z
    (LocallyConstant.evalRingHom z : values →+* M.obj.carrier (i.onSort q.result))
        (@OrderedEquation.residual _ q sections (inferInstanceAs (CommRing values)) x) =
      @OrderedEquation.residual _ (translateEquation i q) M.obj r
        (translateInput i M q (q.mapInput h x)) := by
  letI : CommRing ((sections).carrier q.result) := inferInstanceAs (CommRing values)
  exact (change_residual i M q (evaluateConstantSections base U z)
    (LocallyConstant.evalRingHom z : values →+* M.obj.carrier (i.onSort q.result))
    (fun _ => rfl) x).symm

/-- 定義域への所属を保つ値環の変更も、同じ点の同じ翻訳入力に作用する。 -/
theorem copying_residual_map (z : U.left) (x : q.jointInputs sections)
    {N : Model T} [t : CommRing (N.obj.carrier (i.onSort q.result))] (f : M ⟶ N)
    (b : M.obj.carrier (i.onSort q.result) →+* N.obj.carrier (i.onSort q.result))
    (hf : ∀ x, b x = f.hom.onSort (i.onSort q.result) x) :
    let h := evaluateConstantSections base U z
    let y := translateInput i M q (q.mapInput h x)
    @OrderedEquation.residual _ (translateEquation i q) N.obj t
        ((translateEquation i q).mapInput f.hom y) =
      b ((LocallyConstant.evalRingHom z : values →+* M.obj.carrier (i.onSort q.result))
        (@OrderedEquation.residual _ q sections (inferInstanceAs (CommRing values)) x)) := by
  intro h y
  rw [copying_residual]
  letI : CommRing (M.obj.carrier (translateEquation i q).result) := r
  letI : CommRing (N.obj.carrier (translateEquation i q).result) := t
  exact ((translateEquation i q).residual_map f.hom b hf y).symm.trans (hf _).symm

end SHIGURE.Transport
