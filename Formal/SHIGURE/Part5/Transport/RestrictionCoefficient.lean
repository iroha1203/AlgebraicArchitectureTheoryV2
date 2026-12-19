import Formal.SHIGURE.Part5.Transport.RestrictionCandidate
import Formal.SHIGURE.Part5.Transport.ContextPaste

/-!
# 構成14.10c　型・パラメータ・証人の係数変更

## Implementation notes

設定14.9(4) の係数変更を、同じ始点・終点を持つ二経路の合成が等しい
任意の係数代数の正方形で示す。第8章の多項式、頂点の係数構造、組立済みの
候補の各合成則を用いる。未検査の出力にも同じ議論を適用するため、
規則写像全体の等式を先に示し、証人の組には既存の `Typed.witnesses` を使う。
-/

open SHIGURE.ConstrainedChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Restriction

variable {k R S T U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k T] [Algebra k U] (D : Input k)

/-- 設定14.9(4) の単位。定義8.5 の全中間型と規則パラメータを保つ。 -/
theorem change_id : change D (AlgHom.id k R) = Typed.identity (data D R) := by
  apply RuleMap.ext
  · funext t x
    rcases t with _ | ⟨i,t⟩
    · let c : IndexedDiagramCandidate D.spec R := x
      exact congrArg (fun y => (⟨c.1,y⟩ : IndexedDiagramCandidate D.spec R))
        (CandidateDiagram.mapCoefficients_id c.2)
    rcases t with _ | (⟨v,_ | slot⟩ | _)
    · exact CandidateDiagram.mapCoefficients_id (P := D.spec i) x
    · exact CoefficientStructure.map_id (sig := (D.spec i).signature v)
        (rank := (D.spec i).rank v) x
    · exact MvPolynomial.map_id
        (show MvPolynomial (slot.variables ((D.spec i).signature v) ((D.spec i).rank v)) R from x)
    · rfl
  · funext r p
    rcases r with ⟨i,⟨v,⟨_,_ | _ | _ | _⟩ | _⟩ | _ | _⟩ | _ <;> rfl

/-- 設定14.9(4) の合成。算術式の係数と組立に使う全パラメータに順に作用する。 -/
theorem change_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    Typed.chain (change D b) (change D c) = change D (c.comp b) := by
  apply RuleMap.ext
  · funext t x
    rcases t with _ | ⟨i,t⟩
    · let d : IndexedDiagramCandidate D.spec R := x
      exact congrArg (fun y => (⟨d.1,y⟩ : IndexedDiagramCandidate D.spec U))
        (CandidateDiagram.mapCoefficients_comp d.2 b c)
    rcases t with _ | (⟨v,_ | slot⟩ | _)
    · exact CandidateDiagram.mapCoefficients_comp (P := D.spec i) x b c
    · exact CoefficientStructure.map_comp (sig := (D.spec i).signature v)
        (rank := (D.spec i).rank v) x b.toRingHom c.toRingHom
    · exact MvPolynomial.map_map b.toRingHom c.toRingHom
        (show MvPolynomial (slot.variables ((D.spec i).signature v) ((D.spec i).rank v)) R from x)
    · rfl
  · funext r p
    rcases r with ⟨i,⟨v,⟨_,_ | _ | _ | _⟩ | _⟩ | _ | _⟩ | _ <;> rfl

/-- 構成14.10c の未検査の記録では単元の逆元欄を含めて恒等射が作用する。 -/
theorem rawMap_id (x : Raw D R) : rawMap D (AlgHom.id k R) x = x := rfl

/-- 構成14.10c の生記録上の成分計算。許容条件の成否は仮定しない。 -/
theorem rawMap_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) (x : Raw D R) :
    rawMap D c (rawMap D b x) = rawMap D (c.comp b) x := rfl

/-- 設定14.9(4) の単位を、生記録を出力とする規則の全型にも適用する。 -/
theorem rawChange_id : rawChange D (AlgHom.id k R) = Typed.identity (rawData D R) := by
  apply RuleMap.ext
  · funext t x
    cases t with
    | none => exact rawMap_id D x
    | some i => exact congrArg (fun f => f.onData (some i) x) (change_id (R := R) D)
  · have h := congrArg RuleMap.onParameter (change_id (R := R) D)
    exact h

/-- 設定14.9(4) の合成を、生記録を出力とする規則の全型にも適用する。 -/
theorem rawChange_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U) :
    Typed.chain (rawChange D b) (rawChange D c) = rawChange D (c.comp b) := by
  apply RuleMap.ext
  · funext t x
    cases t with
    | none => exact rawMap_comp D b c x
    | some i => exact congrArg (fun f => f.onData (some i) x) (change_comp D b c)
  · have h := congrArg RuleMap.onParameter (change_comp D b c)
    exact h

/-- 設定14.9(4) の証人の単位則。空の組を含めて各葉の恒等写像から従う。 -/
private theorem map_identity {A : RuleShape.{u}} {X : RuleData.{u,u} A}
    (W : Witness A) (x : W.Value X) : W.map (Typed.identity X) x = x := by
  induction W with
  | empty => cases x; rfl
  | atom i => rfl
  | pair a b ha hb =>
    obtain ⟨x,y⟩ := x
    rw [Witness.map_pair, ha, hb]

/-- 構成14.10c の正規形と中間型からなる証人の組に対する単位則。 -/
theorem witness_id (W : Witness (indexedDiagramRuleShape D.spec)) (x : W.Value (data D R)) :
    W.map (change D (AlgHom.id k R)) x = x := by
  rw [change_id, map_identity]

/-- 構成14.10c の正規形と中間型からなる証人の組に対する合成則。 -/
theorem witness_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U)
    (W : Witness (indexedDiagramRuleShape D.spec)) (x : W.Value (data D R)) :
    W.map (change D c) (W.map (change D b) x) = W.map (change D (c.comp b)) x := by
  rw [← Typed.chain_witness, change_comp]

/-- 構成14.10c の未検査の記録を保持する証人の組に対する単位則。 -/
theorem rawWitness_id (W : Witness (indexedDiagramRuleShape D.spec))
    (x : W.Value (rawData D R)) : W.map (rawChange D (AlgHom.id k R)) x = x := by
  rw [rawChange_id, map_identity]

/-- 構成14.10c の未検査の記録を保持する証人の組に対する合成則。 -/
theorem rawWitness_comp (b : R →ₐ[k] S) (c : S →ₐ[k] U)
    (W : Witness (indexedDiagramRuleShape D.spec)) (x : W.Value (rawData D R)) :
    W.map (rawChange D c) (W.map (rawChange D b) x) = W.map (rawChange D (c.comp b)) x := by
  rw [← Typed.chain_witness, rawChange_comp]

/-- 設定14.9(4) の `Typed` への接続。規則写像が等しければ、両成分で等しい。 -/
private theorem typed_of_chain {A : RuleShape.{u}} {X Y Z V : RuleData.{u,u} A}
    {f : RuleMap X Y} {g : RuleMap Y V} {a : RuleMap X Z} {d : RuleMap Z V}
    (e : Typed.chain f g = Typed.chain a d) : Typed f g a d where
  data i x := congrArg (fun m => m.onData i x) e
  parameter r p := congrArg (fun m => m.onParameter r p) e

variable {b : R →ₐ[k] S} {c : S →ₐ[k] U} {a : R →ₐ[k] T} {d : T →ₐ[k] U}
  (e : c.comp b = d.comp a)
include e

/-- 設定14.9(4) の係数正方形。各型とパラメータの可換式を同時に与える。 -/
theorem change_square : Typed (change D b) (change D c) (change D a) (change D d) :=
  typed_of_chain (by rw [change_comp, change_comp, e])

/-- 設定14.9(4) の係数正方形は未検査の記録と各中間型でも可換である。 -/
theorem rawChange_square :
    Typed (rawChange D b) (rawChange D c) (rawChange D a) (rawChange D d) :=
  typed_of_chain (by rw [rawChange_comp, rawChange_comp, e])

/-- 構成14.10c の係数正方形の出力を、全ての生記録上で計算する。 -/
theorem rawMap_square (x : Raw D R) :
    rawMap D c (rawMap D b x) = rawMap D d (rawMap D a x) :=
  (rawChange_square D e).data none x

/-- 設定14.9(4) の任意の証人の組に対して、出力と中間型の両方で可換となる。 -/
theorem witness_square (W : Witness (indexedDiagramRuleShape D.spec)) (x : W.Value (data D R)) :
    W.map (change D c) (W.map (change D b) x) = W.map (change D d) (W.map (change D a) x) :=
  (change_square D e).witnesses W x

/-- 設定14.9(4) の証人の組に未検査の記録が含まれる場合の可換式。 -/
theorem rawWitness_square (W : Witness (indexedDiagramRuleShape D.spec))
    (x : W.Value (rawData D R)) :
    W.map (rawChange D c) (W.map (rawChange D b) x) =
      W.map (rawChange D d) (W.map (rawChange D a) x) :=
  (rawChange_square D e).witnesses W x

end SHIGURE.Transport.Constraint.Restriction
