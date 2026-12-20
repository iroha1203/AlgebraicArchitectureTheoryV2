import Formal.SHIGURE.Part5.Spectral.FrameUnary
import Formal.SHIGURE.Part2.Quotient.BasedRealizationGeometry

/-!
# 構成D.7・16.31　式 (6.4) の右作用と特性多項式

## Implementation notes

第6章の基底は自由な加群層から担体への同型なので、入力側で正方向、
出力側で逆方向に適用する。幾何点の行列だけでは大域係数の一致が分からないため、
任意の試験スキーム上の実現について作用と大域多項式を比較する。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
    {P : AffineLawPresentation k sig} {rank : sig.SortType → ℕ} {B T : Scheme.{u}}
    {b : B ⟶ Spec (CommRingCat.of k)} {s : sig.SortType} (t : Unary k sig s s)

/-- 構成D.7 の指定された大域基底での特性多項式。恒等射の引き戻し同型で比較する。 -/
theorem characteristic_basis {M : B.Modules} {n : ℕ}
    (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n) (A : End M)
    (e : Marked.freeModuleSheaf B n ≅ M) :
    characteristic A hM = freeChar B n (e.hom ≫ A ≫ e.inv) := by
  have h := characteristic_frame hM A (𝟙 B) (e ≪≫ ((Scheme.Modules.pullbackId B).app M).symm)
  change Polynomial.map (RingHom.id _) _ = _ at h
  rw [Polynomial.map_id] at h
  refine h.trans (congrArg (freeChar B n) ?_)
  simp only [inFrame_eq, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [(Scheme.Modules.pullbackId B).hom.naturality_assoc, Iso.inv_hom_id_app_assoc]
  rfl

variable (E : Marked.SchemeBasedRealization P rank b)
    (g : ∀ r, Aut (Marked.freeModuleSheaf B (rank r)))

/-- 構成16.31 の線形式を指定基底で評価した行列。 -/
def Unary.basedMatrix :=
  mat B (rank s) ((E.basis s).hom ≫ t.sheafMap E.realization ≫ (E.basis s).inv)

/-- 構成D.7 の因子は実現の基底行列の特性多項式。 -/
theorem Unary.charpoly_basedMatrix :
    (t.basedMatrix E).charpoly = t.factor E.realization :=
  (characteristic_basis (E.realization.property.1 s) _ (E.basis s)).symm

/-- 定理D.8 の右作用の共役公式。式 (6.4) と同じフレーム変更を用いる。 -/
theorem Unary.basedMatrix_change :
    t.basedMatrix (changeBasedFrame P rank E g) =
      (freeSheafAutomorphismMulEquiv B (rank s) (g s))⁻¹.val * t.basedMatrix E *
        (freeSheafAutomorphismMulEquiv B (rank s) (g s)).val := by
  unfold basedMatrix
  rw [← mat_conj]
  simp only [changeBasedFrame, Iso.trans_hom, Iso.trans_inv, Category.assoc]

/-- 定理D.8 の作用図式での比較。第6章の有限 sort の基底付き実現空間に
対する右作用を計算し、同じ変換で局所多項式が保存されることを示す。 -/
theorem Unary.based_action [Finite sig.SortType] :
    CartesianMonoidalCategory.lift (basedPoint P rank E) (frameGroupPoint rank b g) ≫
      (basedAction P rank).action = basedPoint P rank (changeBasedFrame P rank E g) ∧
    (t.basedMatrix (changeBasedFrame P rank E g)).charpoly = (t.basedMatrix E).charpoly := by
  refine ⟨basedAction_onFrames P rank E g, ?_⟩
  rw [basedMatrix_change, Matrix.charpoly_units_conj']

end SHIGURE.Diagnostic.Spectral
