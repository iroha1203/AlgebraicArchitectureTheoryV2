import Formal.SHIGURE.Part5.Geometry.ScalarInput
import Formal.SHIGURE.Part5.Geometry.RootDual

/-!
# 定理16.9　双対数の二つの読み出しの合流

## Implementation notes

補題D.1 の実際の冪零元を使い、零だけを持つ支持と空支持を区別する。
-/

open SHIGURE.FiniteRoot
noncomputable section
namespace SHIGURE.Diagnostic.Scalar

variable {k Ω : Type*} [CommRing k] [Field Ω] (b : Dual k →+* Ω)

/-- 補題D.1 の二つの異なる元から生じる定理16.9 のラベルは幾何点で一致する。 -/
theorem pair_label :
    pair k true ≠ pair k false ∧
    (data (fun _ : Unit => b ∘ pair k)).value () true =
      (data (fun _ : Unit => b ∘ pair k)).value () false :=
  ⟨(pair_test k b).1, (map_epsilon k b).trans (map_zero b).symm⟩

/-- 定理16.9 の値零のラベルは ε だけを含む支持で見え、空支持では見えない。 -/
theorem pair_seen {K : Cells} (U : Support K Bool) (h : U.FaceMono) :
    let a := fun _ : Unit => b ∘ pair k
    let P := input a U h
    let w : Set.range (a ()) := ⟨0, false, map_zero b⟩
    let V := labelSet (data a).value P.q P.surj ⟨(),w⟩
    (∃ s ∈ ({true} : Set Bool), s ∈ V) ∧ ¬ (∃ s ∈ (∅ : Set Bool), s ∈ V) := by
  intro a P w V
  exact ⟨(seen_iff a U h () w {true}).mpr ⟨true, rfl, map_epsilon k b⟩,
    fun e => e.choose_spec.1⟩

end SHIGURE.Diagnostic.Scalar
