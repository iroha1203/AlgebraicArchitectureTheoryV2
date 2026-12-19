import Formal.SHIGURE.Part5.Transport.SolutionFixed
import Formal.SHIGURE.Part5.Transport.SolutionFormula
import Mathlib.CategoryTheory.Types.Basic

/-!
# 定理14.10　同じ記録に対する異なる固定同定

## Implementation notes

一点図式の二つの同定を、指定された点の像によって区別する。
同定を捨てると評価条件を判定できないことを検査する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
noncomputable section
namespace SHIGURE.Transport.Solution.Identification

/-- 二点集合を値にもつ一点図式。 -/
def diagram : Discrete Unit ⥤ Type := (Functor.const _).obj Bool

/-- 記録から同定前の図式を取り出す。 -/
def extract : Discrete Unit ⥤ (Discrete Unit ⥤ Type) := (Functor.const _).obj diagram

/-- 二点の交換を成分に持つ図式同型。 -/
def flip : diagram ≅ diagram :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)) (by
      intros
      exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- 同じ記録に指定した同定を付ける。 -/
def mark (α : diagram ≅ diagram) : EndpointFiber extract diagram :=
  endpointFiberObj _ _ (.mk ()) α

/-- 同定を適用した後の点を原始読み取りとする。 -/
def origin : EndpointFiber extract diagram ⥤ Discrete Bool where
  obj x := .mk (x.iso.hom.app (.mk ()) false)
  map {x y} f := by
    have h : y.iso.hom = x.iso.hom := (Category.id_comp _).symm.trans
      (endpointFiber_hom_condition extract diagram f)
    exact eqToHom (congrArg (fun η => Discrete.mk (η.app (.mk ()) false)) h.symm)

/-- 同じ記録に同じ条件を課しても同定によって成否が異なる。 -/
theorem detects :
    (mark (Iso.refl _)).fst = (mark flip).fst ∧
    (Formula.leaf origin).eval (mark (Iso.refl _)) ∈ ({false} : Set Bool) ∧
    (Formula.leaf origin).eval (mark flip) ∉ ({false} : Set Bool) :=
  ⟨rfl,rfl,Ne.symm Bool.false_ne_true⟩

/-- 恒等輸送で交換同定の効果が残る。 -/
theorem retained :
    (Formula.leaf origin).eval ((fixedDiagramMap (𝟭 _) (𝟭 _) (X := extract)
      (X' := extract) (Iso.refl _) diagram).obj (mark flip)) = true := rfl

end SHIGURE.Transport.Solution.Identification
