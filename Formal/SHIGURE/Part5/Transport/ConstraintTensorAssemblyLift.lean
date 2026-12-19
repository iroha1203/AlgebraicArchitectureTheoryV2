import Formal.SHIGURE.Part5.Transport.ConstraintTensorAssembly

/-!
# 構成14.10c　テンソル候補を出力する規則の適用域

## Implementation notes

第8章の組み立てで出力が指定されたテンソル候補の忘却と一致するとき、
多項式の次数検査、係数と行列、指定逆元をそれぞれ元の組み立てから取り出す。
-/

open SHIGURE.ConstrainedChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates

universe u
namespace SHIGURE.Transport.Constraint.Tensor

variable {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k) [Algebra k R]
variable
  (x : (j : Fin (Nat.card (DiagramAssemblySlot P))) →
    diagramRuleData P R (diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j)))
  (y : (j : Fin (Nat.card (DiagramAssemblySlot (spec P)))) →
    diagramRuleData (spec P) R
      (diagramAssemblyType (spec P) ((diagramAssemblyEnumeration (spec P)).symm j)))
  (h : ∀ j, drop P (diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j))
    (cast (congrArg (diagramRuleData (spec P) R)
      (assembly_type P ((diagramAssemblyEnumeration P).symm j))) (y j)) = x j)

include h

/-- 構成14.10c の補題。各引数の忘却が一致し、多項式規則の出力がテンソル候補の
忘却になれば、追加方程式のある組み立ても定義されて同じ候補を返す。 -/
theorem assembly_lift
    (hx : DiagramAssemblyDefined P ((diagramAssemblyInputsEquiv P R).symm x))
    (c : CandidateDiagram (spec P) R)
    (hc : diagramAssemblyCandidate P _ hx = Tensor.forget (P := P) c) :
    ∃ hy : DiagramAssemblyDefined (spec P) ((diagramAssemblyInputsEquiv (spec P) R).symm y),
      diagramAssemblyCandidate (spec P) _ hy = c := by
  obtain ⟨hv, hd, hi⟩ := assembly_readout P x y h
  refine assembly_of_candidate (spec P) ((diagramAssemblyInputsEquiv (spec P) R).symm y)
    c ?_ ?_ ?_
  · intro v
    rw [hv v]
    exact hx.bounds v
  · have he : diagramAssemblyRaw P ((diagramAssemblyInputsEquiv P R).symm x) =
        forgetData (P := P) c.data := congrArg CandidateDiagram.data hc
    exact congrArg (packData (P := P)) (hd.symm.trans he)
  · have he : diagramAssemblyInverse P ((diagramAssemblyInputsEquiv P R).symm x) =
        c.unitInverse := congrArg CandidateDiagram.unitInverse hc
    exact hi.symm.trans he

end SHIGURE.Transport.Constraint.Tensor
