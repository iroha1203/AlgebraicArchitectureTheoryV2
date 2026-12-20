import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionDegrees

/-!
# 第16章 §16.7・構成16.28　修復複体の零延長での座標

## Implementation notes

定理11.21–11.22 の比較は自然数次数の加法群、第V部の整数比較は整数次数の
加群に値を取る。コホモロジー群だけを比較すると指定修復や再同定の代表が
消えるので、零延長の各項を元の群に戻し、比較と微分を任意の元で照合する。
-/

open CategoryTheory SHIGURE.Exhaustion
universe u
noncomputable section
namespace SHIGURE.Ariadne.Integral

/-- 構成16.28 の零延長に対し、第11章の非負次数の座標に戻す加法同型。 -/
def readAt (C : CochainComplex Ab.{u} ℕ) (j : ℕ) :
    (regrade.obj C).X (j : ℤ) ≃+ C.X j :=
  (nonnegative C (a := j) (b := (j : ℤ)) (by simp)).toLinearEquiv.toAddEquiv

/-- §16.7 の指定修復との比較。定理11.21 の任意のコチェイン写像を
構成16.28 と同じ零延長で運ぶと各次数で元の比較を回収できる。 -/
theorem readAt_map {C D : CochainComplex Ab.{u} ℕ} (F : C ⟶ D) (j : ℕ)
    (x : (regrade.obj C).X (j : ℤ)) :
    readAt D j ((regrade.map F).f (j : ℤ) x) = F.f j (readAt C j x) :=
  ConcreteCategory.congr_hom (nonnegative_natural F (a := j) (b := (j : ℤ)) (by simp)) x

/-- §16.7 の次数の対照。第11章の任意の非負次数の複体について、
二つの非負次数の間の微分は零延長によって変わらない。 -/
theorem readAt_d (C : CochainComplex Ab.{u} ℕ) (i j : ℕ)
    (x : (regrade.obj C).X (i : ℤ)) :
    readAt C j ((regrade.obj C).d (i : ℤ) (j : ℤ) x) = C.d i j (readAt C i x) := by
  let K := (integers.mapHomologicalComplex _).obj C
  let e := ComplexShape.embeddingUpIntGE 0
  have hi : e.f i = (i : ℤ) := by simp [e]
  have hj : e.f j = (j : ℤ) := by simp [e]
  have h := congrArg (fun f => f ≫ (K.extendXIso e hj).hom) (K.extend_d_eq e hi hj)
  dsimp only at h
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact ConcreteCategory.congr_hom h x

end SHIGURE.Ariadne.Integral
