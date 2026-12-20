import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Overlap
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Coordinates

/-!
# 例20.15　実セル交差の零次の二座標

## Implementation notes

二座標は本文の順に w₋₁、w₀ とする。第二座標と第一座標の差を取ることで
後に余核を係数体と同定し、(0,1) が周期 1 に対応する向きを固定できる。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の二頂点での評価。 -/
def meetRead : LinearMap.ker (((fineMeet k).cells ()).d0 Λ) →ₗ[Λ] Λ × Λ where
  toFun x := (x.val (firstVertex k), x.val (secondVertex k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 例20.15 の実セル交差では二つの値が閉元を一意に定める。 -/
theorem meetRead_injective : Function.Injective (meetRead k Λ) := by
  intro x y h
  apply Subtype.ext
  funext p
  rcases meet_vertices k p with rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- 例20.15 の実セル交差では辺が無いので二つの値は独立。 -/
theorem meetRead_surjective : Function.Surjective (meetRead k Λ) := by
  classical
  rintro ⟨x, y⟩
  let z (p : ((fineMeet k).cells ()).V) := if p = firstVertex k then x else y
  have h : ((fineMeet k).cells ()).d0 Λ z = 0 :=
    funext fun e => ((meet_no_edges k).false e).elim
  refine ⟨⟨z, h⟩, ?_⟩
  change (z (firstVertex k), z (secondVertex k)) = _
  simp [z, (first_ne_second k).symm]

/-- 例20.15 での交差の H⁰ から実際に両頂点での座標を得る同型。 -/
def meetCoord : ((fineMeet k).complex Λ).homology 0 ≃ₗ[Λ] Λ × Λ :=
  (singleClass (fineMeet k) Λ).symm.trans (LinearEquiv.ofBijective (meetRead k Λ)
    ⟨meetRead_injective k Λ, meetRead_surjective k Λ⟩)

/-- 例20.15 で代表を与えたときの交差の座標。 -/
theorem meetCoord_class (z : LinearMap.ker (((fineMeet k).cells ()).d0 Λ)) :
    meetCoord k Λ (singleClass (fineMeet k) Λ z) =
      (z.val (firstVertex k), z.val (secondVertex k)) := by
  rw [meetCoord, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- 例20.15 の交差で定数関数は対角を与える。 -/
theorem meetCoord_constant (x : Λ) :
    meetCoord k Λ (constantClass (fineMeet k) Λ x) = (x, x) :=
  meetCoord_class k Λ (constantVertex _ Λ x)

end
end SHIGURE.LawSupport.Cycle
