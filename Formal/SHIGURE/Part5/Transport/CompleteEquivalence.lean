import Formal.SHIGURE.Part5.Transport.CompleteMeaning
import Formal.SHIGURE.Part5.Transport.CompleteEvaluation

/-!
# 系14.10a　同じ完全対応で作った目標への解族の同値

## Implementation notes

生記録と許容条件、原始読み取り、各演算、評価条件を独立に定める。
各原始式に対する証明を定理14.10 に渡し、始域・終域の双方を扱う。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {B : Type i'} [Category.{k'} B]
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A) (F : A ≌ B)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type m} {E' : Type m} (t : Formula (RecordEndpointFiber Φ p a) E)
    (l : Evaluation.Layout.{_,_,m,m} t) (j : E ≃ E') (V : Test E)

/-- 原始記録と端点の同じ比較を使う固定同定付き記録の同値。 -/
def markedEquivalence :
    RecordEndpointFiber Φ p a ≌
      RecordEndpointFiber (C.meaning H Q hQ Φ F.functor) p (F.functor.core.obj a) :=
  letI := C.marked_equivalence H Q hQ Φ F.functor p a
  (C.marked H Q hQ Φ F.functor p a).asEquivalence

/-- 対応先の有限式。 -/
abbrev formula := Evaluation.move (C.markedEquivalence H Q hQ Φ F p a) t l j

/-- 定理14.10 で得られる実際の解族関手。 -/
def solutions :
    Fiber t V.holds ⥤ Fiber (C.formula H Q hQ Φ F p a t l j) (V.move j).holds :=
  (C.reading H Q hQ).solutions F.functor (C.square H Q hQ Φ F.functor) p a
    (Evaluation.respects (C.markedEquivalence H Q hQ Φ F p a) t l j)
    (fun {x} => (V.move_iff j x).mpr)

/-- 系14.10a の一般形。仮定したのは意味圏の完全対応と各成分の座標である。 -/
theorem equivalent : (C.solutions H Q hQ Φ F p a t l j V).IsEquivalence := by
  letI : (C.reading H Q hQ).raw.IsEquivalence := C.raw_equivalence
  exact (C.reading H Q hQ).solutions_equivalence F.functor (C.square H Q hQ Φ F.functor) p a
    (Evaluation.respects (C.markedEquivalence H Q hQ Φ F p a) t l j)
    (V := V.holds) (V' := (V.move j).holds) (fun {x} => (V.move_iff j x).mpr)
    (fun x => (C.accepts H Q hQ S.outputType x).mp)
    (fun x => (V.move_iff j (t.eval x)).mp)

end Coordinates
end SHIGURE.Transport.Solution.Complete
