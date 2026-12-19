import Formal.SHIGURE.Part5.Operations.ReadMap

/-!
# 構成16.28　整数診断複体から有理診断複体への係数写像

## Implementation notes

構成16.12 の操作側の整数加群を保つため、診断側には整数にスカラーを制限した
`integralView` を使う。各次数の座標写像を個別に比較するだけでは微分との整合が
残るので、定義16.1 の端点差と三辺の交代和を保つ短複体の射を構成する。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Diagnostic.Operation

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

/-- 構成16.28 の `cast` の各成分。定義16.1 のラベル別のセルの各座標に
整数から有理数への加法準同型を適用する。 -/
private def castCoords {I : Type*} (J : I → Type*) :
    (∀ i, J i → ℤ) →ₗ[ℤ] (∀ i, J i → ℚ) :=
  LinearMap.pi fun i => LinearMap.pi fun x =>
    (Int.castAddHom ℚ).toIntLinearMap.comp
      ((LinearMap.proj (R := ℤ) (φ := fun _ : J i => ℤ) x).comp
        (LinearMap.proj (R := ℤ) (φ := fun i => J i → ℤ) i))

/-- 構成16.28 の診断係数の写像。定義16.1 の任意の入力で両微分と可換である。 -/
def cast : integralView P ℤ ⟶ integralView P ℚ where
  τ₁ := ModuleCat.ofHom (castCoords fun a => (P.visible a).V)
  τ₂ := ModuleCat.ofHom (castCoords fun a => (P.visible a).E)
  τ₃ := ModuleCat.ofHom (castCoords fun a => (P.visible a).F)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a e
    change (P.visible a).d0 ℚ (fun v => (x a v : ℚ)) e = ((P.visible a).d0 ℤ (x a) e : ℚ)
    rw [Cells.d0_apply, Cells.d0_apply, Int.cast_sub]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a f
    change (P.visible a).d1 ℚ (fun e => (x a e : ℚ)) f = ((P.visible a).d1 ℤ (x a) f : ℚ)
    rw [Cells.d1_apply, Cells.d1_apply, Int.cast_add, Int.cast_sub]

/-- 構成16.28 の `cast` の零次成分。定義16.1 の各可視頂点で値を移す。 -/
theorem cast_vertex (x : Family.C0 P.visible ℤ) (a) (v : (P.visible a).V) :
    (cast P).τ₁ x a v = (x a v : ℚ) := rfl

/-- 構成16.28 の `cast` の一次成分。定義16.1 の各可視辺で値を移す。 -/
theorem cast_edge (x : Family.C1 P.visible ℤ) (a) (e : (P.visible a).E) :
    (cast P).τ₂ x a e = (x a e : ℚ) := rfl

/-- 構成16.28 の `cast` の二次成分。定義16.1 の各可視面で値を移す。 -/
theorem cast_face (x : Family.C2 P.visible ℤ) (a) (f : (P.visible a).F) :
    (cast P).τ₃ x a f = (x a f : ℚ) := rfl

/-- 構成16.28 の全次数での比較の一致。構成16.12 のラベルを保つ関係と単純グラフの下で、
整数比較に診断係数の写像を合成すると有理数係数の比較に一致する。 -/
theorem F_comp_cast {R : L × S → L × S → Prop} (h : Preserves D R) (hk : Simple K) :
    F P h ℤ hk ≫ Three.map (cast P) = F P h ℚ hk := by
  apply Three.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨n⟩
    funext a v
    change (cast P).τ₁ ((F P h ℤ hk).f 0 (ULift.up n)) a v = (F P h ℚ hk).f 0 (ULift.up n) a v
    rw [F_zero, F_zero, cast_vertex, readVertex_apply, readVertex_apply, Int.cast_id]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨g⟩
    funext a e
    change (cast P).τ₂ ((F P h ℤ hk).f 1 (ULift.up g)) a e = (F P h ℚ hk).f 1 (ULift.up g) a e
    rw [F_one, F_one, cast_edge, readEdge_apply, readEdge_apply, Int.cast_id]
  · change (F P h ℤ hk).f 2 ≫ (cast P).τ₃ = (F P h ℚ hk).f 2
    rw [F_two, F_two, Limits.zero_comp]

end SHIGURE.Diagnostic.Operation
