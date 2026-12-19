import Formal.SHIGURE.Part5.Arithmetic.PrimitiveCoordinates
import Formal.SHIGURE.Part5.Arithmetic.PrimitiveAction

/-!
# 定理16.29　全閉元の反映から指定修復への適用

## Implementation notes

零性反映はすべての整数閉元への条件である。基準操作と指定面比較から欠陥保存が得られる場合に、その条件を一つの指定右辺に適用して実修復の存在を引き戻す。
-/

open CategoryTheory Quiver
universe u v w t i j m n s r w' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  (φ : ∀ x, R.A x →+ R'.A x)
variable (h : ∀ e : Edge V, ∀ a : R.A e.1,
  φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))
  (L : Layout K) (S : Set L.Candidate) (H : Frame K R) (H' : Frame K R')
open SHIGURE.Exhaustion

open SHIGURE.Diagnostic SHIGURE.IntegerRegulator.Reflection
variable (hd : atEnds φ K.tgt H.delta = H'.delta)
  (e : L.P.Fixed H) (a : H.Coherent) (e' : L.P.Fixed H') (a' : H'.Coherent)
local notation "Fₛ" => inducedMap φ h L S H H'

include hd in
/-- 定理16.29 の比較は元の右辺 −δ を目標の右辺に移す。hd は基準操作と面比較から
`base_defect` で得られ、閉性は第11章の固定条件と 3 セルの整合性による。 -/
theorem induced_target :
    mapCocycle Fₛ 2 (target L H S e a) = target L H' S e' a' := by
  apply Subtype.ext
  apply (faces L H' S).injective
  rw [mapCocycle_val, induced_faces, faces_target, faces_target, map_neg]
  exact congrArg Neg.neg (Subtype.ext hd)

include hd e a e' a' in
/-- 定理16.29 の条件 1 が成り立てば、指定修復の存在が比較前後で同値になる。
順方向は実際の修復を送り、逆方向にのみ全閉元の反映を用いる。 -/
theorem repair_iff_of_reflects (hr : Reflects Fₛ 2) :
    Nonempty (Repair H L S) ↔ Nonempty (Repair H' L S) := by
  refine ⟨Nonempty.map (sendRepairs φ h L S hd).obj, ?_⟩
  rw [repair_iff L H S e a, repair_iff L H' S e' a']
  intro hz
  apply (classOf_eq_zero_iff _ _ (target L H S e a)).mp
  apply hr
  change HomologicalComplex.homologyMap Fₛ 2 (classOf _ _ _) = 0
  rw [homologyMap_classOf, induced_target φ h L S H H' hd e a e' a', classOf_eq_zero_iff]
  exact hz

end SHIGURE.Ariadne.Integral
