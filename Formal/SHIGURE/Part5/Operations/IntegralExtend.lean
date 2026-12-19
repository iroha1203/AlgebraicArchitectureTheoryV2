import Formal.SHIGURE.Part5.Diagnostics.IntegralRational
import Formal.SHIGURE.Part5.Operations.ReadMap

/-!
# 構成16.28　整数比較を有理数へ拡張した写像と構成16.12 の比較の一致

## Implementation notes

構成16.12 の `F` は、操作側を整数加群に保ち、診断側のスカラーを整数に制限する。
このため有理数係数の `F` には `LinearMap.liftBaseChange` を使って操作側だけを拡張する。
整数係数の `F` には両側の基底変更を行い、`Input.rationalCoords` で診断側を同定する。
各次数で元の `F` の成分を使うことで、生成元上の値の一致をテンソル積全体に移す。
-/

universe u v w z
noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R) (hk : Simple K)

/-- 構成16.28 の次数零の有理拡張。構成16.12 のラベル保存と単純グラフの仮定の下で、
可視頂点の整数読み出しが有理数係数の比較を与える。 -/
theorem rationalCoords_comp_F_zero :
    let _ := P.finite_labels
    let f : ULift.{v} (K.V → Moves R) →ₗ[ℤ] Family.C0 P.visible ℤ := ((F P h ℤ hk).f 0).hom
    let g : ULift.{v} (K.V → Moves R) →ₗ[ℤ] Family.C0 P.visible ℚ := ((F P h ℚ hk).f 0).hom
    (Input.rationalCoords (fun a => (P.visible a).V)).toLinearMap.comp (f.baseChange ℚ) =
      g.liftBaseChange ℚ := by
  intro _ f g
  apply Input.rationalCoords_comp_baseChange
  rintro ⟨n⟩ a x
  change (F P h ℚ hk).f 0 (ULift.up n) a x = ((F P h ℤ hk).f 0 (ULift.up n) a x : ℚ)
  rw [F_zero, F_zero, readVertex_apply, readVertex_apply, Int.cast_id]

/-- 構成16.28 の次数一の有理拡張。構成16.12 のラベル保存と単純グラフの仮定の下で、
可視辺の整数読み出しが有理数係数の比較を与える。 -/
theorem rationalCoords_comp_F_one :
    let _ := P.finite_labels
    let f : ULift.{v} (K.E → Moves R) →ₗ[ℤ] Family.C1 P.visible ℤ := ((F P h ℤ hk).f 1).hom
    let g : ULift.{v} (K.E → Moves R) →ₗ[ℤ] Family.C1 P.visible ℚ := ((F P h ℚ hk).f 1).hom
    (Input.rationalCoords (fun a => (P.visible a).E)).toLinearMap.comp (f.baseChange ℚ) =
      g.liftBaseChange ℚ := by
  intro _ f g
  apply Input.rationalCoords_comp_baseChange
  rintro ⟨n⟩ a e
  change (F P h ℚ hk).f 1 (ULift.up n) a e = ((F P h ℤ hk).f 1 (ULift.up n) a e : ℚ)
  rw [F_one, F_one, readEdge_apply, readEdge_apply, Int.cast_id]

/-- 構成16.28 の次数二の有理拡張。構成16.12 のラベルを保つ関係と面のない単純グラフでは、
整数係数と有理数係数の比較はともに零写像である。 -/
theorem rationalCoords_comp_F_two :
    let _ := P.finite_labels
    let f : PUnit.{max u v z + 1} →ₗ[ℤ] Family.C2 P.visible ℤ := ((F P h ℤ hk).f 2).hom
    let g : PUnit.{max u v z + 1} →ₗ[ℤ] Family.C2 P.visible ℚ := ((F P h ℚ hk).f 2).hom
    (Input.rationalCoords (fun a => (P.visible a).F)).toLinearMap.comp (f.baseChange ℚ) =
      g.liftBaseChange ℚ := by
  intro _ f g
  apply Input.rationalCoords_comp_baseChange
  intro n a x
  change (F P h ℚ hk).f 2 n a x = ((F P h ℤ hk).f 2 n a x : ℚ)
  rw [F_two, F_two]
  exact (Int.cast_zero (R := ℚ)).symm

end SHIGURE.Diagnostic.Operation
