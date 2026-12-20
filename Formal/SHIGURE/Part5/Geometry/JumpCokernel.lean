import Formal.SHIGURE.Part5.Diagnostics.MayerArea
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# 例16.11　合流で生じる一次コホモロジーと零次差制限の余核

## Implementation notes

命題16.10 の二つの値ブロックを定理16.24 の領域で表す。
例16.11 の道と一辺に共通する性質として、それぞれの一次コホモロジーの消滅を使う。
定理16.25 の体係数での計算では一般の診断係数環を扱えないので、定義16.1 の
可換環上で長完全列の連結射に加群の第一同型定理を適用する。
-/

open CategoryTheory SHIGURE.Diagnostic.Gluing
noncomputable section
namespace SHIGURE.Diagnostic.Jump

variable {K : Cells} {T I : Type*} (P : Area K T I) (Λ : Type*) [CommRing Λ] (A B : Set T)
    (ha : Subsingleton (((P.part A).complex Λ).homology 1))
    (hb : Subsingleton (((P.part B).complex Λ).homology 1))

include ha hb in
/-- 例16.11 の余核計算の補題。二つの局所項の一次が消えるので、
命題16.10 の合流後の任意の一次類は交差の零次類から生じる。 -/
theorem delta_surjective : Function.Surjective (P.delta Λ A B 0).hom := by
  intro x
  apply ((P.exact_sequence Λ A B 0).2.2 x).mp
  apply (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective
  exact Prod.ext (ha.elim _ _) (hb.elim _ _)

/-- 例16.11 の増加例で使う同型。局所の一次がともに消えるとき、
命題16.10 の零次差制限の像を連結射の核と同定する。 -/
def cokernelEquiv :
    (((P.meet A B).complex Λ).homology 0 ⧸ LinearMap.range (P.toMeet Λ A B 0).hom) ≃ₗ[Λ]
      ((P.part (A ∪ B)).complex Λ).homology 1 :=
  (Submodule.quotEquivOfEq _ _ (P.exact_sequence Λ A B 0).2.1.linearMap_ker_eq.symm).trans
    ((P.delta Λ A B 0).hom.quotKerEquivOfSurjective (delta_surjective P Λ A B ha hb))

/-- 例16.11 の局所一次消滅の下で、交差の任意の零次類の剰余類に対する
`cokernelEquiv` の値を命題16.10 の連結射で計算する。 -/
theorem cokernelEquiv_mk (z : ((P.meet A B).complex Λ).homology 0) :
    cokernelEquiv P Λ A B ha hb (Submodule.Quotient.mk z) = (P.delta Λ A B 0).hom z := rfl

include ha hb in
/-- 例16.11 の増加が非自明な場合の帰結。局所の一次が消え、合流後に非零な
一次類があるとき、命題16.10 の零次差制限の像から外れる類が交差にある。 -/
theorem not_surjective_toMeet_zero [Nontrivial (((P.part (A ∪ B)).complex Λ).homology 1)] :
    ¬ Function.Surjective (P.toMeet Λ A B 0).hom := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : ((P.part (A ∪ B)).complex Λ).homology 1)
  obtain ⟨z, hz⟩ := delta_surjective P Λ A B ha hb x
  exact hx (hz.symm.trans (((P.exact_sequence Λ A B 0).2.1 z).mpr (h z)))

end SHIGURE.Diagnostic.Jump
