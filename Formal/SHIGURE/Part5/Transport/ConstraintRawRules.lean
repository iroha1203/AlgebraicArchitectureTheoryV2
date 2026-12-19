import Formal.SHIGURE.Part5.Transport.ConstraintRaw
import Formal.SHIGURE.Part5.Transport.ConstraintReading

/-!
# 構成14.10c　生記録を出力型とする多項式規則の係数変更

## Implementation notes

組立済みの記録だけを出力型に取ると、定義8.1 の許容条件に反する記録を扱えない。
そこで出力型を `Raw` とし、許容部分集合を `valid` で独立に定める。
定義8.5 の残差方程式と単元方程式は組立規則の適用域にも残す。
翻訳添字を付ける最後の規則で `normal` の逆写像を使い、全成分を生記録に戻す。
設定14.9(1) のうち適用域の保存と解釈との可換性を `rawChange` で、
各型の許容条件の保存を `raw_preserves` で示す。
-/

open SHIGURE.ConstrainedChanges

universe u

noncomputable section
namespace SHIGURE.Transport.Constraint

variable {k : Type u} [CommRing k] (D : Input k)

/-- 定義8.5 の有限表示と係数代数に対し、定義8.1 の出力型に全ての生記録を取る。 -/
def rawData (R : Type u) [CommRing R] [Algebra k R] :
    RuleData (indexedDiagramRuleShape D.spec) where
  Data
    | some t => (data D R).Data (some t)
    | none => Raw D R
  Parameter := (data D R).Parameter
  domain
    | .inl ⟨i, r⟩ => (data D R).domain (.inl ⟨i, r⟩)
    | .inr i => (data D R).domain (.inr i)
  interpret
    | .inl ⟨i, r⟩, x => (data D R).interpret (.inl ⟨i, r⟩) x
    | .inr i, x => ((normal D R).symm ((data D R).interpret (.inr i) x)).val

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- 構成14.10c の係数代数射を中間値とパラメータに作用させ、全出力に `rawMap` を使う。 -/
def rawChange (b : R →ₐ[k] S) : RuleMap (rawData D R) (rawData D S) where
  onData
    | some t => (change D b).onData (some t)
    | none => rawMap D b
  onParameter := (change D b).onParameter
  domain_mem r x := by
    rcases r with ⟨i, r⟩ | i
    · exact (change D b).domain_mem (.inl ⟨i, r⟩) x
    · exact (change D b).domain_mem (.inr i) x
  interpret_comm r x := by
    rcases r with ⟨i, r⟩ | i
    · exact (change D b).interpret_comm (.inl ⟨i, r⟩) x
    · exact (normal_change D b ((data D R).interpret (.inr i) x)).symm

/-- 定義8.1 の許容部分集合。中間値には各翻訳の条件を、出力には定義8.5 の全条件を課す。 -/
def rawQ (R : Type u) [CommRing R] [Algebra k R] : AdmissibleData (rawData D R)
  | some ⟨i, t⟩ => localQ (D.spec i) R t
  | none => {x | valid D x}

/-- 設定14.9(1) の `rawChange` に対する補題。任意の係数代数射が各型の `rawQ` を保つ。 -/
theorem raw_preserves (b : R →ₐ[k] S) (t : IndexedDiagramRuleType D.spec) :
    Set.MapsTo ((rawChange D b).onData t) (rawQ D R t) (rawQ D S t) := by
  rcases t with _ | ⟨i, t⟩
  · intro x h
    exact valid_map D b (x := x) h
  · exact preserves D b (some ⟨i, t⟩)

end SHIGURE.Transport.Constraint
