import Formal.SHIGURE.Part5.Transport.CompleteRouteIso
import Formal.SHIGURE.Part5.Transport.CompleteEquivalence
import Formal.SHIGURE.Part5.Transport.ContextReading

/-!
# 系14.10a　始域と終域での経路の実現

## Implementation notes

両端のいずれでも、意味射を運んでから端点を取る作用と端点関手の
直接の共役を照合する。二つの表示で解族関手の比較射への作用も一致する。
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
    {E E' : Type m} (t : Formula (RecordEndpointFiber Φ p a) E)
    (l : Evaluation.Layout.{_,_,m,m} t) (j : E ≃ E') (V : Test E)

/-- 許容記録の往復を選んだ端点における経路の入力として使う。 -/
theorem lift_equivalence :
    (Reindex.lift (X := Reading.atEnd Φ p a t V.holds) (C.undoIso H Q hQ)
      F.functor.core).IsEquivalence := by
  cases p
  · exact C.marked_equivalence H Q hQ Φ F.functor .source a
  · exact C.marked_equivalence H Q hQ Φ F.functor .target a

/-- 文脈の比較で使う横の解族関手。 -/
def horizontalSolutions :=
  letI := C.lift_equivalence H Q hQ Φ F p a t V
  (Reindex.horizontal (X := Reading.atEnd Φ p a t V.holds)
    (C.undoIso H Q hQ) F.functor.core j l V).run
    (Reindex.valid (X := Reading.atEnd Φ p a t V.holds)
      (C.undoIso H Q hQ) F.functor.core j l V rfl)

/-- 始域の同定を含む横辺は実際の定理14.10 の解族関手。 -/
theorem source_route (s : Formula (RecordEndpointFiber Φ .source a) E)
    (d : Evaluation.Layout.{_,_,m,m} s) :
    C.horizontalSolutions H Q hQ Φ F .source a s d j V =
      C.solutions H Q hQ Φ F .source a s d j V := rfl

/-- 終域の同定についても同じ関手を得る。 -/
theorem target_route (s : Formula (RecordEndpointFiber Φ .target a) E)
    (d : Evaluation.Layout.{_,_,m,m} s) :
    C.horizontalSolutions H Q hQ Φ F .target a s d j V =
      C.solutions H Q hQ Φ F .target a s d j V := rfl

end Coordinates
end SHIGURE.Transport.Solution.Complete
