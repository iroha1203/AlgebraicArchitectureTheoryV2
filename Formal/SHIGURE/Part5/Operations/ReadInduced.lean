import Formal.SHIGURE.Part5.Operations.ReadTarget
import Formal.SHIGURE.Part5.Operations.ActualClass

/-!
# 構成16.12　診断類の生成と誘導写像

## Implementation notes

実際の遷移から計算した不一致を直接読み取る。二つの表示の同型で移した一次の誘導写像について、全ての辺関数の代表上でこの読み取りと一致することを示す。
代表上の商写像だけを与える方法では、定理16.20 の写像錐に必要な複体射が得られない。
ReadClass と ReadTarget の同型を介して複体射の誘導写像を元の二つの一次類の間で比較する。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R)
  (Λ : Type r) [CommRing Λ]

/-- 構成16.12 の実複体の宇宙変更で類の零性は変わらない。 -/
theorem toEdgeClass_zero_iff (M : Cells.{z}) (B : L × S → L × S → Prop) (g : M.E → Moves B) :
    toEdgeClass M B g = 0 ↔ raisedClass.{u,v,z} M B g = 0 := by
  rw [toEdgeClass_apply,edgeClass_zero_iff,raisedClass_zero]

/-- 構成16.12 の比較用の実複体への一次類の同型。 -/
def actualEquiv (M : Cells.{z}) (B : L × S → L × S → Prop) :=
  sameQuotient (toEdgeClass M B) (raisedClass.{u,v,z} M B) (toEdgeClass_surjective M B) (raisedClass_surjective.{u,v,z} M B)
    (toEdgeClass_zero_iff M B)

/-- 構成16.12 の比較用の実複体に同じ辺の代表を送る。 -/
theorem actualEquiv_apply (M : Cells.{z}) (B : L × S → L × S → Prop) (g : M.E → Moves B) :
    actualEquiv.{u,v,z} M B (edgeClass M B g) = raisedClass M B g :=
  sameQuotient_apply (toEdgeClass M B) (raisedClass.{u,v,z} M B) (toEdgeClass_surjective M B) (raisedClass_surjective M B)
    (toEdgeClass_zero_iff M B) g

variable (hk : Simple K)

/-- 構成16.12 の F が一次に誘導する写像を元の二つのコホモロジーの間で表す。 -/
def induced : (actual K R).homology 1 →ₗ[ℤ] P.H Λ 1 :=
  (diagnosticEquiv P Λ hk).toLinearMap.comp
    ((HomologicalComplex.homologyMap (F P h Λ hk) 1).hom.comp
      (actualEquiv.{u,max v r,z} K R).toLinearMap)

/-- 構成16.12 の誘導写像は各辺の実際の値を対応する可視座標で読む。 -/
theorem induced_apply (g : K.E → Moves R) :
    induced P h Λ hk (edgeClass K R g) = visibleClass P Λ hk (readEdge P h Λ g) := by
  rw [induced,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.coe_coe,actualEquiv_apply]
  change diagnosticEquiv _ _ _ (HomologicalComplex.homologyMap (F P h Λ hk) 1
    (classOf _ 1 (raisedClosed (K := K) g))) = _
  rw [homologyMap_classOf, ← diagnosticEquiv_apply]
  apply congrArg (diagnosticEquiv P Λ hk)
  change _ = classOf _ 1 (integralClosed P Λ hk (readEdge P h Λ g))
  apply congrArg (classOf _ 1)
  apply Subtype.ext
  rw [mapCocycle_val]
  exact F_one P h Λ hk g

variable (ξ : K.E → Moves R) (p : K.V → Moves R)

/-- 構成16.12 の診断類。遷移と状態から計算した不一致の読み取りを代表とする。 -/
def diag := visibleClass P Λ hk (readEdge P h Λ (mismatch K R ξ p))

/-- 構成16.12 の診断類の代表は同じ不一致の可視辺での値である。 -/
theorem diag_eq_visibleClass :
    diag P h Λ hk ξ p = visibleClass P Λ hk (readEdge P h Λ (mismatch K R ξ p)) := rfl

/-- 構成16.12 の指定された実際の障害と診断類を F の誘導写像で結ぶ。 -/
theorem diag_eq : diag P h Λ hk ξ p = induced P h Λ hk (obstruction K R ξ p) :=
  (induced_apply P h Λ hk _).symm

/-- 構成16.12 の状態の取り替えで診断類は変わらない。 -/
theorem diag_add (n : K.V → Moves R) :
    diag P h Λ hk ξ (p + n) = diag P h Λ hk ξ p := by
  rw [diag_eq,obstruction_add,diag_eq]

/-- 構成16.12 の原点の取り替えで診断類は変わらない。 -/
theorem diag_changeOrigin (n : K.V → Moves R) :
    diag P h Λ hk (ξ - diff K R n) (p - n) = diag P h Λ hk ξ p := by
  rw [diag_eq,obstruction_changeOrigin,diag_eq]

end SHIGURE.Diagnostic.Operation
