import Formal.SHIGURE.Part5.Transport.EndpointClass
import Formal.SHIGURE.Part5.Transport.Lift

/-!
# 定理15.12　冪等射付き比較の正規化の核

## Implementation notes

定義15.7 の元の比較を保つ条件を正規化の核の内部で読む。定理15.8 の核は同じ二条件を逆の順序で取った群である。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Endpoint

open Normalization
variable {C : Type u} [Category.{v} C] (P : Marked.Comparison C)

/-- 定理15.12 を定義15.7 に適用する際の K の表示。各端点の中心化群から観測核に移す。 -/
def markedPair : (Marked.project P).ker ≃* Pair (Marked.observe C) P.left P.right where
  toFun g := (⟨Marked.centralEquiv _ g.val.1, congrArg Prod.fst (MonoidHom.mem_ker.mp g.property)⟩,
    ⟨Marked.centralEquiv _ g.val.2, congrArg Prod.snd (MonoidHom.mem_ker.mp g.property)⟩)
  invFun a :=
    ⟨((Marked.centralEquiv _).symm a.1.val, (Marked.centralEquiv _).symm a.2.val),
      Prod.ext a.1.property a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- 定理15.12 の二つの観測核に移した元を定義15.7 の両端点で読む。 -/
theorem markedPair_val (g : (Marked.project P).ker) :
    ((markedPair P g).1.val.hom.f, (markedPair P g).2.val.hom.f) =
      (g.val.1.val.hom, g.val.2.val.hom) := rfl

/-- 定理15.12 の L を定義15.7 の正規化の核の中で取る。 -/
abbrev markedCompatible := (Marked.compatible P).subgroupOf (Marked.project P).ker

/-- 定理15.12 の L を定理15.8 の同じ適合核と同定する。 -/
def liftKernel : markedCompatible P ≃* Lifting.kernel (Marked.project P) (Marked.compatible P) where
  toFun g := ⟨⟨g.val.val, g.property⟩, g.val.property⟩
  invFun g := ⟨⟨g.val.val, g.property⟩, g.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- 定理15.12 と定理15.8 の L の表示を変えても、元の端点対は変わらない。 -/
theorem liftKernel_val (g : markedCompatible P) : (liftKernel P g).val.val = g.val.val := rfl

/-- 定理15.12 の同型比較の仮定のもと、元の比較の可換性と端点での適合条件を同一視する。 -/
theorem markedPair_mem [IsIso P.hom] (g : (Marked.project P).ker) :
    g ∈ markedCompatible P ↔
      markedPair P g ∈ compatible (Marked.observe C) (asIso P.hom) := by
  rw [Subgroup.mem_subgroupOf, Marked.mem_compatible, mem_compatible]
  exact ⟨fun h => Marked.hom_ext h, fun h =>
    congrArg (fun f : P.left ⟶ P.right => f.f) h⟩

end SHIGURE.Transport.Endpoint
