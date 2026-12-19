import Formal.SHIGURE.Part5.Transport.CompleteTestTypes
import Formal.SHIGURE.Part5.Transport.CompleteAtoms
import Formal.SHIGURE.Part5.Transport.CompleteModeFamily
import Formal.SHIGURE.Part5.Transport.CompletePrimitiveEvaluation

/-!
# 系14.10a　構成14.4 だけから作る条件付き解族の同値

## Implementation notes

同じ実現の同型から原始型の対応を取り出して記録・パラメータ・式・
評価値に用いる。規則の適用域と許容領域には元の表示だけを指定する。
比較射と規則出力の共役、両端の同定、値条件の反映は構成の結果である。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k n h g
noncomputable section
namespace SHIGURE.Transport.Solution.Complete

variable {I : Type i} {K : I → Type i} {J : Type k} [Category.{n} J]
    {r : J ⥤ Exact.Base K} {M : Jᵒᵖ ⥤ Cat.{h,g}} (D : Exact.Row r M)
    {b b' : J}
variable (e : b ≅ b')
    (c : ∀ X : D.projection.Fiber b,
      Exact.Evaluation.Change (D := D.evaluation) X.val (D.atSource e X))
variable {S : RuleShape.{u}} {R : RuleData.{u,i} S} [Groupoid.{w} (R.Data S.outputType)]
    {W : Witness S} (H : Rules.{u,i,w,z} R W)
    (Q : ∀ j, Condition (Atom.map D e c) (R.Data j)) (hQ : ∀ j, (Q j).test.holds = H.Q j)

/-- 系14.10a。複製・テンソル・多項式の各実現で、選んだ完全対応から
原始成分を取り出し、同一の対応により評価条件付きの両端の解族を運ぶ。 -/
theorem from_row
    (d : ∀ j, RecordType (Atom.map D e c) (R.Data j))
    (pars : ∀ r, RecordType (Atom.map D e c) (R.Parameter r))
    (test : ∀ r, Condition (Atom.map D e c) (R.Parameter r × ((j : Fin (S.arity r)) → R.Data (S.inputType r j))))
    (describes : ∀ r, (test r).test.holds = R.domain r)
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid (D.projection.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid (D.projection.Fiber b))
    {E : Type i} (t : Formula (RecordEndpointFiber Φ p a) E)
    (l : Evaluation.TypedLayout (Atom.map D e c) t)
    (out : RecordType (Atom.map D e c) E) (V : Condition (Atom.map D e c) E) :
    ((RecordType.coordinates (R := R) d pars (fun r => (test r).test) describes).solutions
      H (fun j => (Q j).test) hQ Φ
      ((D.family e c).equivalence (D.standard e.symm)) p a t
      (Evaluation.layout (e := Atom.map D e c) t l) out.change V.test).IsEquivalence :=
  Coordinates.family_equivalent _ H (fun j => (Q j).test) hQ D e c Φ p a t _ _ V.test

end SHIGURE.Transport.Solution.Complete
