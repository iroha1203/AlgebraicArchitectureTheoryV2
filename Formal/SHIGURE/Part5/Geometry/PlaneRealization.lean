import Formal.SHIGURE.Part5.Geometry.PlanePoints
import Formal.SHIGURE.Part5.Geometry.LineIndicator

/-!
# 命題D.5・定理16.27　平面の原始表示と一次診断次元

## Implementation notes

二変数多項式環には恒等写像を代表の切断として使う。有限表示の存在から
任意に表示を選ぶと、二つの単項操作と λ, μ の対応が見えなくなる。
補題D.2 の一つの閉路を使うことで命題D.5 の四つの Source を保つ。
`Line.indicatorFiber` は `Line.schemeIso` の逆射で幾何点を実現スキームに移し、
その上の構成16.8 の複体の茎を取る。
-/

open CategoryTheory AlgebraicGeometry MvPolynomial
noncomputable section
namespace SHIGURE.Diagnostic.Plane

/-- 命題D.5 の λ, μ を定理D.3 の二つの操作の係数とする表示。関係式はない。 -/
def presentation : Algebra.Presentation ℚ Coord (Fin 2) (Fin 0) where
  val := X
  σ' := id
  aeval_val_σ' := aeval_X_left_apply
  relation := Fin.elim0
  span_range_relation_eq_ker := by
    rw [Set.range_eq_empty, Ideal.span_empty, Algebra.Generators.ker_eq_ker_aeval_val]
    ext p
    rw [Ideal.mem_bot, RingHom.mem_ker]
    change p = 0 ↔ aeval X p = 0
    rw [aeval_X_left_apply]

/-- 命題D.5 の原始読み出しの API。補題D.2 の辺を閉路順に並べる。 -/
theorem readout_edges (i : Fin 3) :
    Line.readout presentation (Indicator.read (fun _ : Fin 1 => X 0) (X 1) (some i)) =
      ![0, X 0, 0] i := by
  rw [Line.readout_eq]
  fin_cases i <;> rfl

/-- 命題D.5 の全支持 Source の API。同じ普遍実現の第二の係数を読む。 -/
theorem readout_full :
    Line.readout presentation (Indicator.read (fun _ : Fin 1 => X 0) (X 1) none) = X 1 := by
  rw [Line.readout_eq, Indicator.read_none]

/-- 命題D.5 の次元公式。定理16.27 の幾何点 `x` と診断係数体 `Λ` は独立に取る。
補題D.2 の茎との比較で、二変数の零・非零条件を点の素イデアルで判定する。 -/
theorem finrank_indicator (Λ : Type) [Field Λ] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of Coord)) :
    Module.finrank Λ
      ((Line.indicatorFiber presentation (fun _ : Fin 1 => X 0) (X 1) Λ x).homology 1) =
      beta (x (⊥ : PrimeSpectrum Ω)) := by
  have e := Line.indicatorFiberIso presentation (fun _ : Fin 1 => X 0) (X 1) Λ x
  refine ((HomologicalComplex.homologyFunctor _ _ 1).mapIso e).toLinearEquiv.finrank_eq.trans ?_
  refine (Indicator.finrank_fiber (fun _ : Fin 1 => X 0) (X 1) Λ x).trans ?_
  unfold beta
  split
  · rename_i h
    exact (if_pos ⟨h.1 0, h.2⟩).symm
  · rename_i h
    exact (if_neg (fun p => h ⟨fun _ => p.1, p.2⟩)).symm

end SHIGURE.Diagnostic.Plane
