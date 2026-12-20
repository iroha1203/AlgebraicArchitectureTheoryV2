import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Primitive

/-!
# 定理20.13　空支持での比較

## Implementation notes

空支持では発生ラベルを使えない。そこで辺関数が空の関数であることから
定義16.1 の一次の類がすべて消えることを示す。頂点原始元を用いる一般の
消滅条件は定理20.14 の道にも適用する。
-/

namespace SHIGURE.LawSupport

open Diagnostic
universe s u v w r

variable (k : Type r) [Field k] (K : Cells.{u})

/-- 定理20.13 の空支持と定理20.14 の森に共通の消滅条件。 -/
theorem h1_zero_of_exact (h : ∀ z : K.E → k, ∃ x, K.d0 k x = z) :
    Subsingleton ((K.cochains k).homology 1) := by
  have hz (y : ((K.cochains k).homology 1)) : y = 0 := by
    obtain ⟨z, rfl⟩ := classOf_surjective _ 1 y
    rw [classOf_eq_zero_iff]
    change z.val ∈ LinearMap.range ((K.cochains k).d 0 1).hom
    rw [Cells.cochains_d_zero]
    exact h z.val
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- 可視な辺が一つもないとき、定義16.1 の H¹ は零。 -/
theorem h1_no_edges (h : IsEmpty K.E) : Subsingleton ((K.cochains k).homology 1) :=
  h1_zero_of_exact k K fun _ => ⟨0, funext fun e => (h.false e).elim⟩

/-- 定理20.13 の空支持では辺が一つも可視でない。 -/
theorem h1_empty {T : Type v} (B : Support K T) (h : B.FaceMono) :
    Subsingleton (((B.visible h ∅).cochains k).homology 1) := by
  apply h1_no_edges
  exact ⟨fun e => by
    obtain ⟨_, _, hn⟩ := e.property
    exact hn⟩

/-- 定理20.13 の空の支持部分集合における比較は両側で H¹ が零のため同型。 -/
theorem Primitive.one_empty {S : Type s} {T : Type v} {U : Type w} {K M : Cells.{u}}
    (P : Primitive S T U K M) : Function.Bijective (P.one k ∅) := by
  haveI := h1_empty k M P.right P.right_mono
  haveI : Subsingleton (((P.fineCells (P.ρ ⁻¹' ∅)).cochains k).homology 1) := by
    rw [Set.preimage_empty]
    exact h1_empty k K P.left P.left_mono
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end SHIGURE.LawSupport
