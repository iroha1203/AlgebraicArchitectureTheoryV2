import Formal.SHIGURE.Part5.Transport.IntertwiningCollapse
import Formal.SHIGURE.Part5.Transport.IntertwiningWitness

/-!
# 構成14.10c　Law の失敗に隠れる誤った逆元

## Implementation notes

全要素を等置する Law のある階数 1 の例に定数の単元条件を加える。
係数を任意に変えても全条件の成否は同じである二つの記録を、逆元だけで区別する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient
noncomputable section
namespace SHIGURE.Transport.Constraint.Intertwining.Collapse

/-- Law に依存しない定数 1 の単元条件。 -/
def withUnit : PolynomialDiagramSpec ℤ :=
  { rankOne with UnitName := Unit, unitFinite := inferInstance, unitValue := fun _ => 1 }

/-- 同じ二定数の係数を固定し、逆元欄だけを変える。 -/
def entry (t : ℤ) : Raw (single withUnit) ℤ where
  index := ⟨PUnit.unit⟩
  data := ⟨record.data.coefficients,record.data.matrices,record.data.parameters⟩
  inverse _ := t

/-- 許容されるなら、変数に 0 と 1 を代入して零環であることが従う。 -/
theorem collapse {A : Type} [CommRing A] [Algebra ℤ A] (x : Raw (single withUnit) A)
    (h : valid (single withUnit) x) : (0 : A) = 1 := by
  letI : IsEmpty signature.Rel := rankOne.relationEmpty Vertex.point
  letI : IsEmpty signature.Partial := rankOne.partialEmpty Vertex.point
  let V : NaturalStructure A signature (fun _ => 1) := x.data.vertex Vertex.point
  have q := (equation.holds_all_iff_coeff_zero V).mpr (h.1 Vertex.point ())
  have e := (equation.holds_iff_totalValue V A).mp (q A)
    (Assignment.cons (fun _ => 0) (Assignment.cons (fun _ => 1) Assignment.empty))
  exact congrFun e (0 : Fin 1)

/-- 係数を変えても二記録の許容判定の成否は一致する。 -/
theorem same_decision {A : Type} [CommRing A] [Algebra ℤ A] (b : ℤ →ₐ[ℤ] A) :
    valid (single withUnit) (rawMap (single withUnit) b (entry 1)) ↔
      valid (single withUnit) (rawMap (single withUnit) b (entry 0)) := by
  have same (e : (0 : A) = 1) : rawMap (single withUnit) b (entry 1) =
      rawMap (single withUnit) b (entry 0) := by
    have h : (fun _ : Unit => b 1) = (fun _ => b 0) := by
      funext i
      rw [map_one,map_zero,e]
    exact congrArg (fun t : Unit → A => (⟨(entry 1).index,
      (entry 1).data.mapCoefficients b,t⟩ : Raw (single withUnit) A)) h
  constructor
  · intro p
    exact (same (collapse _ p)) ▸ p
  · intro p
    exact (same (collapse _ p)).symm ▸ p

/-- 二つの記録には同じ構造の恒等比較がある。 -/
theorem same_graph :
    Matches (sameTerms withUnit) (entry 1) (entry 0)
      (Label.identity (single withUnit) ℤ (entry 1).index) := by
  have h := matches_id withUnit (entry 1)
  exact ⟨⟨h.1.primitive,h.1.square,h.1.source,h.1.target,h.1.fixed,h.1.parameter⟩,
    ⟨h.2.primitive,h.2.square,h.2.source,h.2.target,h.2.fixed,h.2.parameter⟩⟩

/-- 正しい逆元は Law が成立しない時点で確認できる。 -/
theorem units_one : units (entry 1) := by
  intro i
  change (1 : ℤ) * MvPolynomial.aeval (entry 1).data.coordinates
    (1 : MvPolynomial withUnit.Coordinate ℤ) = 1
  rw [map_one,mul_one]

/-- 0 は整数環の 1 の逆元にならない。 -/
theorem not_units_zero : ¬ units (entry 0) :=
  fun h => zero_ne_one ((zero_mul _).symm.trans (h ()))

/-- Law を外す前から逆元の誤記が比較を排除する。 -/
theorem no_correspondence (f : Label (single withUnit) ℤ (entry 1).index (entry 0).index) :
    ¬ Corresponds (sameTerms withUnit) (entry 1) (entry 0) f :=
  fun h => not_units_zero ((units_iff h).mp units_one)

end SHIGURE.Transport.Constraint.Intertwining.Collapse
