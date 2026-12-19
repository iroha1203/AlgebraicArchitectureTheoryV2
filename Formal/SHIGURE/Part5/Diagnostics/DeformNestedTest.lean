import Formal.SHIGURE.Part5.Diagnostics.DeformNestedNatural
import Formal.SHIGURE.Part5.Diagnostics.DeformMixTest
import Formal.SHIGURE.Part5.Diagnostics.DeformPrimitive

/-!
# 定理16.22　二被覆における逆像と支持包含の検査

## Implementation notes

一点への reading を二点に細分し、辺を再三角形化する。同じ列を空領域と全領域に適用することで二つの包含を比較する。終点だけで領域を変える指定も試す。
-/

universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

namespace Sample
open CoverExample

/-- 定理16.22 の二被覆の空領域。 -/
def emptyStart : Stage.{0,0} data := ⟨diagram.cells,Unit,input,∅⟩

/-- 定理16.22 の空領域を同じ二点に引き戻す。 -/
def emptyFine := emptyStart.finer id Function.surjective_id CoverExample.q rfl

/-- 定理16.22 の細分と分割を空領域で行う。 -/
def emptyRoute : Route.{0,0,0} emptyStart (emptyFine.move split) :=
  .refine id Function.surjective_id CoverExample.q rfl (.move split (.nil _))

/-- 定理16.22 の同じ混合列を空領域と全領域で比較する。 -/
def pair : Nested emptyRoute ⟨Set.univ,Set.subset_univ _⟩ ⟨Set.univ,Set.subset_univ _⟩ :=
  .refine (p := emptyStart) (B := ⟨Set.univ,Set.subset_univ _⟩)
    id Function.surjective_id CoverExample.q rfl
      (.move (p := emptyFine) split (.nil (p := emptyFine.move split) ⟨Set.univ,Set.subset_univ _⟩))

/-- 定理16.22 の混合列で二被覆のラベルを選んだ両鎖写像と往復の自然性。 -/
theorem pair_coherent :
    (emptyRoute.both ℤ (some label)).Coherent (route.both ℤ (some label))
      (emptyStart.inc ℤ ⟨Set.univ,Set.subset_univ _⟩ (some label))
      ((emptyFine.move split).inc ℤ ⟨Set.univ,Set.subset_univ _⟩ (some label)) :=
  pair.coherent ℤ (some label)

/-- 定理16.22 の空列では同じ領域を比較しなければならない。 -/
theorem pair_fails : IsEmpty (Nested (Route.nil.{0,0,0} emptyStart)
    ⟨∅,Set.Subset.rfl⟩ ⟨Set.univ,Set.subset_univ _⟩) := by
  constructor
  intro d
  have e : ∅ = (Set.univ : Set Unit) := by
    have eq {p : Stage.{0,0} data} {B C : Upper p}
        (t : Nested (Route.nil.{0,0,0} p) B C) : B = C := by cases t; rfl
    exact congrArg Subtype.val (eq d)
  exact Set.empty_ne_univ e

/-- 定理16.22 の実際の二被覆の辺分割比較で命題16.2 の射を読む。 -/
theorem actual_component :
    let Q := Division.expanded input (false,false)
    let B := (Set.univ : Set Unit)
    Three.map ((Q.restrict B).component (input.restrict B) ℤ
      (Division.cellMap (K := diagram.cells) (false,false)) id rfl (Division.compatible (K := diagram.cells) (false,false))
      ((Division.maps (K := diagram.cells) (false,false) input.support).restrict (Set.mapsTo_id B)) label) =
        ((Division.strong (K := diagram.cells) (false,false) ℤ).restrict
          ((Division.strong_supported (K := diagram.cells) (false,false) ℤ input.support input.mono).inter B)
          (input.restrict B).mono (Q.restrict B).mono
          (labelSet data.value input.q input.surj label)).pullEquiv.hom :=
  Division.component input (false,false) ℤ Set.univ label

end Sample

end SHIGURE.Diagnostic.Deformation
