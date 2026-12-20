import Formal.SHIGURE.Part5.Geometry.RootValueSystem
import Formal.SHIGURE.Part5.Geometry.CellChange
import Formal.SHIGURE.Part5.Geometry.EtaleAdditive

/-!
# 構成16.8・D.7　幾何点での根の関数複体

## Implementation notes

茎を取る関手の加法性により有限直和のまま各成分の同型を組み合わせる。
単一の値が複数の Source に現れる場合にも同じ座標を使うため、根は集合として取る。
茎の座標を直接計算できるよう、三次数の射影との可換性も示す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A Ω : Type u} [CommRing A] [Field Ω] [IsAlgClosed Ω] {B : Scheme.{u}} (t : B ⟶ Spec (.of A))
  {S L : Type u} (P : L → Set S → A[X])
  (d : ∀ l, ∀ {V W : Set S}, V ⊆ W → P l V ∣ P l W) (Λ : Type u) [Ring Λ]
  (x : Spec (.of Ω) ⟶ B) [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

variable (b : A →+* Ω) (hb : Spec.map (ofHom b) = x ≫ t)
  (m : ∀ l V, (P l V).Monic)

/-- 定理16.9・D.8 の幾何点での茎と根の関数複体の同型。
モニック性により各成分で補題D.6 が適用でき、係数写像 `b` は点の表示 `hb` を満たす。 -/
def stalkComplexIso :
    ((point x).sheafFiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex t P d Λ U h) ≅ CellSheaf.complex (valueSystem P d b Λ) U h :=
  CellSheaf.complexIso (system t P d Λ) (valueSystem P d b Λ)
    (point x).sheafFiber (stalkSystemIso t P d b Λ m x hb) U h

/-- 定理16.9・D.8 の頂点成分は、射影の茎と根の値への評価の合成。 -/
theorem stalkComplexIso_zero (i : K.V) (l : L) :
    (stalkComplexIso t P d Λ x U h b hb m).hom.f 0 ≫
      CellSheaf.proj (valueSystem P d b Λ) U.v i l =
      (point x).sheafFiber.map (CellSheaf.proj (system t P d Λ) U.v i l) ≫
      (stalkSystemIso t P d b Λ m x hb l).hom.app (op (U.v i)) :=
  CellSheaf.complexIso_hom_f_zero_proj (system t P d Λ) (valueSystem P d b Λ)
    (point x).sheafFiber (stalkSystemIso t P d b Λ m x hb) U h i l

/-- 定理16.9・D.8 の辺成分は、射影の茎と根の値への評価の合成。 -/
theorem stalkComplexIso_one (i : K.E) (l : L) :
    (stalkComplexIso t P d Λ x U h b hb m).hom.f 1 ≫
      CellSheaf.proj (valueSystem P d b Λ) U.e i l =
      (point x).sheafFiber.map (CellSheaf.proj (system t P d Λ) U.e i l) ≫
      (stalkSystemIso t P d b Λ m x hb l).hom.app (op (U.e i)) :=
  CellSheaf.complexIso_hom_f_one_proj (system t P d Λ) (valueSystem P d b Λ)
    (point x).sheafFiber (stalkSystemIso t P d b Λ m x hb) U h i l

/-- 定理16.9・D.8 の面成分は、射影の茎と根の値への評価の合成。 -/
theorem stalkComplexIso_two (i : K.F) (l : L) :
    (stalkComplexIso t P d Λ x U h b hb m).hom.f 2 ≫
      CellSheaf.proj (valueSystem P d b Λ) U.f i l =
      (point x).sheafFiber.map (CellSheaf.proj (system t P d Λ) U.f i l) ≫
      (stalkSystemIso t P d b Λ m x hb l).hom.app (op (U.f i)) :=
  CellSheaf.complexIso_hom_f_two_proj (system t P d Λ) (valueSystem P d b Λ)
    (point x).sheafFiber (stalkSystemIso t P d b Λ m x hb) U h i l

end SHIGURE.Diagnostic.RootFamily
