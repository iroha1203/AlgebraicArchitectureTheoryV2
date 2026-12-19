import Formal.SHIGURE.Part5.Transport.ConstraintTensorDrop

/-!
# 構成14.10c　テンソル条件と図式の組み立て

## Implementation notes

有限列の順序を第8章の同値で元の位置に戻し、組み立て前の多項式と各スカラーを比較する。
候補だけを見ても次数上限を超えた単項式の係数は読めないため、次数上限は入力から引き継ぐ。
その他の検査には、候補が保持する全ての配列と指定逆元を使う。
-/

open SHIGURE.ConstrainedChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Tensor

variable {k R : Type u} [CommRing k] [CommRing R] (P : PolynomialDiagramSpec k)

/-- 構成14.10c の補題。追加方程式は頂点・行列・パラメータ・逆元の入力型を保つ。 -/
theorem assembly_type (s : DiagramAssemblySlot P) :
    diagramAssemblyType (spec P) s = diagramAssemblyType P s := by
  cases s <;> rfl

variable [Algebra k R]

/-- 第8章の図式の組み立てで、全ての入力位置に忘却写像を適用する。 -/
private def dropInputs
    (z : (s : DiagramAssemblySlot (spec P)) →
      diagramRuleData (spec P) R (diagramAssemblyType (spec P) s)) :
    (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s) :=
  fun s => drop P (diagramAssemblyType P s)
    (cast (congrArg (diagramRuleData (spec P) R) (assembly_type P s)) (z s))

/-- 構成14.10c の組み立てで、禁止項の検査を忘れても読み出す係数・行列・パラメータは等しい。 -/
private theorem dropInputs_raw
    (z : (s : DiagramAssemblySlot (spec P)) →
      diagramRuleData (spec P) R (diagramAssemblyType (spec P) s)) :
    diagramAssemblyRaw P (dropInputs P z) = forgetData (P := P) (diagramAssemblyRaw (spec P) z) := by
  apply PolynomialDiagramSpec.RawData.ext
  · funext v i
    rcases i with ⟨f, j, ν⟩ | ⟨q, j, ν⟩ <;> rfl
  · rfl
  · rfl

/-- 第8章の各検査を、元の入力の次数上限と候補の全配列・指定逆元の一致から回収する。 -/
theorem assembly_of_candidate
    (z : (s : DiagramAssemblySlot P) → diagramRuleData P R (diagramAssemblyType P s))
    (c : CandidateDiagram P R)
    (hb : ∀ v, (z (.inl v)).HasDegreeBounds (P.degree v))
    (hd : diagramAssemblyRaw P z = c.data)
    (hi : diagramAssemblyInverse P z = c.unitInverse) :
    ∃ hz : DiagramAssemblyDefined P z, diagramAssemblyCandidate P z hz = c := by
  have hz : DiagramAssemblyDefined P z := {
    bounds := hb
    laws := by rw [hd]; exact c.laws
    total := by rw [hd]; exact c.total
    quantity := by rw [hd]; exact c.quantity
    shared := by rw [hd]; exact c.shared
    relations := by rw [hd]; exact c.relations
    fixed := by rw [hd]; exact c.fixed
    equations := by rw [hd]; exact c.equations
    unitEquation := by rw [hd, hi]; exact c.unitEquation }
  exact ⟨hz, CandidateDiagram.eq_of_data_inverse_eq hd hi⟩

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

/-- 構成14.10c の補題。各引数の値が対応すれば、位置を戻した組も対応する。 -/
private theorem assembly_inputs :
    (diagramAssemblyInputsEquiv P R).symm x =
      dropInputs P ((diagramAssemblyInputsEquiv (spec P) R).symm y) := by
  apply (diagramAssemblyInputsEquiv P R).injective
  rw [Equiv.apply_symm_apply]
  funext j
  refine (h j).symm.trans ?_
  exact congrArg (fun t => drop P (diagramAssemblyType P ((diagramAssemblyEnumeration P).symm j))
    (cast (congrArg (diagramRuleData (spec P) R)
      (assembly_type P ((diagramAssemblyEnumeration P).symm j))) t))
    (congrFun ((diagramAssemblyInputsEquiv (spec P) R).apply_symm_apply y) j).symm

/-- 構成14.10c の補題。各引数の忘却が一致すれば、テンソル記録を作る組み立ては
元の多項式規則でも定義され、出力が忘却と可換になる。 -/
theorem assembly_forget
    (hy : DiagramAssemblyDefined (spec P) ((diagramAssemblyInputsEquiv (spec P) R).symm y)) :
    ∃ hx : DiagramAssemblyDefined P ((diagramAssemblyInputsEquiv P R).symm x),
      Tensor.forget (P := P) (diagramAssemblyCandidate (spec P) _ hy) =
        diagramAssemblyCandidate P _ hx := by
  rw [assembly_inputs P x y h]
  obtain ⟨hx, he⟩ := assembly_of_candidate P
    (dropInputs P ((diagramAssemblyInputsEquiv (spec P) R).symm y))
    (Tensor.forget (P := P) (diagramAssemblyCandidate (spec P) _ hy))
    (fun v => hy.bounds v) (dropInputs_raw P _) rfl
  exact ⟨hx, he.symm⟩

/-- 構成14.10c の補題。各入力での一致から、入力の多項式、読み出した全配列、
指定逆元の三つを一度に比較する。入力側の次数検査には最初の一致を使う。 -/
theorem assembly_readout :
    (∀ v, (diagramAssemblyInputsEquiv (spec P) R).symm y (.inl v) =
      (diagramAssemblyInputsEquiv P R).symm x (.inl v)) ∧
    diagramAssemblyRaw P ((diagramAssemblyInputsEquiv P R).symm x) =
      forgetData (P := P) (diagramAssemblyRaw (spec P)
        ((diagramAssemblyInputsEquiv (spec P) R).symm y)) ∧
    diagramAssemblyInverse P ((diagramAssemblyInputsEquiv P R).symm x) =
      diagramAssemblyInverse (spec P) ((diagramAssemblyInputsEquiv (spec P) R).symm y) := by
  rw [assembly_inputs P x y h]
  exact ⟨fun _ => rfl, dropInputs_raw P _, rfl⟩

end SHIGURE.Transport.Constraint.Tensor
