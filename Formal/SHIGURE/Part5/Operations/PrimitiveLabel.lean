import Formal.SHIGURE.Part5.Operations.Primitive
import Mathlib.Logic.Relation

/-!
# 定理16.13　原始関係の連結成分と発生ラベル

## Implementation notes

構成16.12 の任意の関係 `R` に対して `Quot R` を使う。商での等式と有限ジグザグの
対応には `Quot.eqvGen_exact` と `Quot.eqvGen_sound` が使える。最初からラベルの
等号で割ると、例16.14 の同じラベルに属する別々の成分を区別できない。
定理16.13 の関係完全性から単射性を得て、全射と合わせて逆写像を構成する。
この段階ではラベル集合の有限性を使わない。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} (D : ReadingData S L W)
  (R : L × S → L × S → Prop) (h : Preserves D R)

/-- 定理16.13 の成分から発生ラベルへの写像。構成16.12 のラベル保存で商に降りる。 -/
def componentLabel : Quot R → Label D.value :=
  Quot.lift (label D) h

/-- 構成16.12 のラベル保存の下で、`componentLabel` を代表のラベルで計算する。 -/
theorem componentLabel_mk (p : L × S) :
    componentLabel D R h (Quot.mk R p) = label D p := rfl

/-- 定理16.13 の全射性。構成16.12 のラベル保存と発生ラベルの定義から従う。 -/
theorem componentLabel_surjective : Function.Surjective (componentLabel D R h) := by
  intro a
  obtain ⟨p, rfl⟩ := label_surjective D a
  exact ⟨Quot.mk R p, componentLabel_mk D R h p⟩

/-- 定理16.13 の関係完全性の特徴づけ。構成16.12 のラベル保存の下で、
同じラベルの代表が有限ジグザグで結ばれることを成分の等式に移す。 -/
theorem componentLabel_injective_iff :
    Function.Injective (componentLabel D R h) ↔ Complete D R := by
  constructor
  · intro hinj p q hpq
    exact Quot.eqvGen_exact (@hinj (Quot.mk R p) (Quot.mk R q) hpq)
  · intro hc x y
    refine Quot.induction_on₂ x y ?_
    exact fun p q hpq => Quot.eqvGen_sound (hc p q hpq)

/-- 定理16.13 の成分と発生ラベルの同定。構成16.12 のラベル保存に
定理16.13 の関係完全性を加える。 -/
def labelEquiv (hc : Complete D R) : Quot R ≃ Label D.value :=
  Equiv.ofBijective (componentLabel D R h)
    ⟨(componentLabel_injective_iff D R h).mpr hc, componentLabel_surjective D R h⟩

/-- 定理16.13 のラベル保存と関係完全性の下で、`labelEquiv` は原始操作の評価を保つ。 -/
theorem labelEquiv_mk (hc : Complete D R) (p : L × S) :
    labelEquiv D R h hc (Quot.mk R p) = label D p :=
  componentLabel_mk D R h p

/-- 定理16.13 のラベル保存と関係完全性の下で、`labelEquiv` の逆は
指定ラベルを発生させる任意の原始操作の成分を返す。 -/
theorem labelEquiv_symm_label (hc : Complete D R) (p : L × S) :
    (labelEquiv D R h hc).symm (label D p) = Quot.mk R p :=
  (labelEquiv D R h hc).symm_apply_eq.mpr (labelEquiv_mk D R h hc p).symm

end SHIGURE.Diagnostic.Operation
