import Formal.SHIGURE.Part5.Spectral.FrameGlue
import Formal.SHIGURE.Part5.Spectral.FrameLocalChange

/-!
# 構成D.7・16.31　有限局所自由な加群層の大域特性多項式

## Implementation notes

指定された階数で局所フレームを選び、引き戻しの両射影で係数の一致を確認する。
選んだ被覆に限る貼り合わせの式だけでは別の実現への基底変更を扱いにくいので、
任意の試験スキーム上のフレームで特徴付ける。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

open CategoryTheory.Limits
variable {B T : Scheme.{u}} {M : B.Modules} {n : ℕ}
    (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n) (A : End M)

/-- 構成D.7 のモニック多項式の存在。第6章の指定階数の局所自由性を用い、
定理D.8 の任意の試験射とその上の任意の基底に対して局所式を与える。 -/
theorem exists_characteristic (h : SchemeDescent.IsFiniteLocallyFreeOfRank M n) :
    ∃ p : Polynomial Γ(B, ⊤), p.Monic ∧ ∀ {X : Scheme.{u}} (f : X ⟶ B)
      (e : Marked.freeModuleSheaf X n ≅ (Scheme.Modules.pullback f).obj M),
        p.map f.appTop.hom = frameChar A f e := by
  obtain ⟨𝒰, he⟩ := exists_frame_cover h
  let e := fun i => (he i).some
  obtain ⟨p, hm, hp⟩ := exists_glue_charpoly 𝒰
    (fun i => mat (𝒰.X i) n (inFrame A (𝒰.f i) (e i)))
    (fun i j => frameChar_map_eq_of_comm A _ (e i) _ (e j) _ _ pullback.condition)
  refine ⟨p, hm, ?_⟩
  intro X f d
  apply polynomial_ext_of_openCover (𝒰.pullback₁ f)
  intro i
  change (p.map f.appTop.hom).map (pullback.fst f (𝒰.f i)).appTop.hom =
    (frameChar A f d).map (pullback.fst f (𝒰.f i)).appTop.hom
  rw [frameChar_map_eq_of_comm A f d _ (e i) _ _ pullback.condition,
    frameChar_eq, ← hp i, Polynomial.map_map, Polynomial.map_map]
  exact congrArg (fun g => p.map (Scheme.Hom.appTop g).hom) pullback.condition

/-- 構成D.7 の有限局所自由な加群層の自己射の特性多項式。 -/
def characteristic (h : SchemeDescent.IsFiniteLocallyFreeOfRank M n) : Polynomial Γ(B, ⊤) :=
  (exists_characteristic A h).choose

include hM in
/-- 構成D.7 のモニック性。空基底と階数零も許す。 -/
theorem characteristic_monic : (characteristic A hM).Monic :=
  (exists_characteristic A hM).choose_spec.1

/-- 構成D.7 の局所式。定理D.8 で任意の試験射と基底を取るために使う。 -/
theorem characteristic_frame (f : T ⟶ B)
    (e : Marked.freeModuleSheaf T n ≅ (Scheme.Modules.pullback f).obj M) :
    (characteristic A hM).map f.appTop.hom = frameChar A f e :=
  (exists_characteristic A hM).choose_spec.2 f e

end SHIGURE.Diagnostic.Spectral
