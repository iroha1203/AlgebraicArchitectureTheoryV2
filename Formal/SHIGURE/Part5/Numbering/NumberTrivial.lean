import Formal.SHIGURE.Part5.Numbering.NumberAbove
import Formal.SHIGURE.Part5.Numbering.NumberConstant
import Formal.SHIGURE.Part5.Numbering.NumberLocally

/-!
# 命題D.9・定理16.32　分裂切断による順像定数層の自明化

## Implementation notes

小 étale site の任意の対象で、開切断の像の分割を使って局所定数関数を読み取る。
根集合を添字として使えるよう、有限性だけを仮定し基底の選び方に依存しない比較を与える。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open SHIGURE.SmallEtale Opposite
variable {U R : Scheme.{u}} (q : R ⟶ U) (Λ : Type u) [Ring Λ]
  {I : Type u} [Finite I] (s : I → (U ⟶ R)) (hs : ∀ i, s i ≫ q = 𝟙 U)
  [ho : ∀ i, IsOpenImmersion (s i)] (h : ∀ z : R, ∃! i, z ∈ Set.range (s i))

/-- 命題D.9 の被覆が有限個の開切断に分裂するときの、試験スキーム上の読み取り。
開埋込みと像の分割は番号付けのグラフで満たされる。 -/
def readSections (T : U.Etale) : LocallyConstant (above q T) (ULift.{u+1} Λ) ≃ₗ[Λ]
    LocallyConstant (overBase T).left (ULift.{u+1} (I → Λ)) :=
  readEquiv Λ ⟨changeFst q T, (changeFst q T).continuous⟩
    (fun i => ⟨aboveSection q (s i) (hs i) T, (aboveSection q (s i) (hs i) T).continuous⟩)
    (fun i z => congrArg (fun f : (overBase T).left ⟶ (overBase T).left => f z)
      (aboveSection_fst q (s i) (hs i) T))
    (fun i => (aboveSection q (s i) (hs i) T).isOpenMap)
    (fun y => by
      change ∃! i, y ∈ Set.range (aboveSection q (s i) (hs i) T)
      simp only [mem_range_aboveSection]
      exact h _)

/-- 命題D.9 の番号ごとの読み取り公式。 -/
theorem readSections_apply (T : U.Etale) (f : LocallyConstant (above q T) (ULift.{u+1} Λ))
    (z : (overBase T).left) (i : I) :
    (readSections q Λ s hs h T f z).down i = (f (aboveSection q (s i) (hs i) T z)).down :=
  readEquiv_apply _ _ _ _ _ _ _ _ _

/-- 命題D.9 の分裂した根の順像と、関数加群に値を取る局所定数関数の層との同型。
各成分の自然性は切断の引き戻しと細分の可換性から従う。 -/
def trivialization : direct q Λ ≅ locallyConstantModuleSheafOf U Λ (I → Λ) := by
  apply (fullyFaithfulSheafToPresheaf _ _).preimageIso
  refine NatIso.ofComponents (fun T => (readSections q Λ s hs h T.unop).toModuleIso) ?_
  intro T V g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply LocallyConstant.ext
  intro z
  apply ULift.ext
  funext i
  exact congrArg (fun a : (overBase V.unop).left ⟶ above q T.unop =>
    ((show LocallyConstant (above q T.unop) (ULift.{u+1} Λ) from f) (a z)).down)
    (aboveSection_naturality q (s i) (hs i) g.unop)

/-- 命題D.9 の層同型の切断上の値。重なりでの置換作用の比較に使う。 -/
theorem trivialization_apply (T : U.Etale) (f : LocallyConstant (above q T) (ULift.{u+1} Λ))
    (z : (overBase T).left) (i : I) :
    ((show LocallyConstant (overBase T).left (ULift.{u+1} (I → Λ)) from
      (trivialization q Λ s hs h).hom.val.app (op T) f) z).down i =
        (f (aboveSection q (s i) (hs i) T z)).down :=
  readSections_apply q Λ s hs h T f z i

end SHIGURE.Diagnostic.Numbering
