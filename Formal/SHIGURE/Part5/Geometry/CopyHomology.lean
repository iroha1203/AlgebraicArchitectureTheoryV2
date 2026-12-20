import Formal.SHIGURE.Part5.Geometry.CopyTerms

/-!
# 定理D.3　複製した診断複体の一次コホモロジー

## Implementation notes

定理D.3 の有限直和をコピー番号上の依存関数で表す。この表示では空の直和も扱え、
各座標の次元をそのまま加算できる。各コピーでラベルの型が異なるため、ラベルごとに
商を計算し直す代わりに、定義16.1 の閉元を各コピーに制限し、二つの微分との可換性から
類への写像の全射性と核の一致を示す。係数体への制限は次元を取る段階でのみ必要になる。
-/

noncomputable section
universe v w
namespace SHIGURE.Diagnostic.Copies

variable {I : Type} [Finite I] {S : I → Type} [∀ i, Finite (S i)]
  {K : I → Cells.{0}} (U : ∀ i, Support (K i) (S i)) (h : ∀ i, (U i).FaceMono)
  {W : Type v} (a : ∀ i, S i → W) (Λ : Type w) [CommRing Λ]

/-- 定理D.3 の有限個の読み出しと構成16.8 の支持に対する閉元の制限。
第二微分との可換性により任意の診断係数環で定まる。 -/
def restrictCycle (i : I) :
    LinearMap.ker (((diagram U h a).complex Λ).d 1 (1+1)).hom →ₗ[Λ]
      LinearMap.ker (((part U h a i).complex Λ).d 1 (1+1)).hom where
  toFun z := ⟨oneEquiv U h a Λ z.val i, by
    have hz : Family.d1 (diagram U h a).visible Λ z.val = 0 := z.property
    change Family.d1 (part U h a i).visible Λ (oneEquiv U h a Λ z.val i) = 0
    rw [← twoEquiv_d1, hz, map_zero]
    rfl⟩
  map_add' x y := Subtype.ext (congrFun (map_add (oneEquiv U h a Λ) x.val y.val) i)
  map_smul' c x := Subtype.ext (congrFun (map_smul (oneEquiv U h a Λ) c x.val) i)

/-- 定理D.3 の `restrictCycle` の座標公式。制限した閉元の辺関数は
次数一の直和分解の成分である。 -/
theorem restrictCycle_val (i : I)
    (z : LinearMap.ker (((diagram U h a).complex Λ).d 1 (1+1)).hom) :
    (restrictCycle U h a Λ i z).val = oneEquiv U h a Λ z.val i := rfl

/-- 定理D.3 の複製後の閉元を、各コピーに制限した類の族へ送る線形写像。
各成分は定義16.1 の標準射を用いる。 -/
def componentClasses :
    LinearMap.ker (((diagram U h a).complex Λ).d 1 (1+1)).hom →ₗ[Λ]
      (∀ i, (part U h a i).H Λ 1) :=
  LinearMap.pi fun i =>
    (classOf ((part U h a i).complex Λ) 1).comp (restrictCycle U h a Λ i)

/-- 定理D.3 の各コピーで閉元の代表を選び、第二微分との可換性から
`componentClasses` の原像となる全体の閉元を得る。 -/
theorem componentClasses_surjective : Function.Surjective (componentClasses U h a Λ) := by
  intro y
  choose z hz using fun i => classOf_surjective ((part U h a i).complex Λ) 1 (y i)
  obtain ⟨x, hx⟩ := (oneEquiv U h a Λ).surjective (fun i => (z i).val)
  have closed : Family.d1 (diagram U h a).visible Λ x = 0 := by
    apply (twoEquiv U h a Λ).injective
    rw [map_zero]
    funext i
    rw [twoEquiv_d1, hx]
    exact (z i).property
  refine ⟨⟨x, closed⟩, ?_⟩
  funext i
  exact (congrArg (classOf ((part U h a i).complex Λ) 1)
    (show restrictCycle U h a Λ i ⟨x, closed⟩ = z i from
      Subtype.ext (congrFun hx i))).trans (hz i)

/-- 定理D.3 の核の比較。構成16.8 の支持で第一微分と分解が可換なので、
各コピーにある原始元を全体の原始元へ戻せる。 -/
theorem ker_componentClasses :
    (classOf ((diagram U h a).complex Λ) 1).ker = (componentClasses U h a Λ).ker := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, classOf_eq_zero_iff]
  change z.val ∈ LinearMap.range (Family.d0 (diagram U h a).visible Λ) ↔
    componentClasses U h a Λ z = 0
  have hi (i : I) : componentClasses U h a Λ z i = 0 ↔
      oneEquiv U h a Λ z.val i ∈ LinearMap.range (Family.d0 (part U h a i).visible Λ) :=
    classOf_eq_zero_iff _ _ (restrictCycle U h a Λ i z)
  constructor
  · rintro ⟨x, hx⟩
    funext i
    apply (hi i).mpr
    exact ⟨zeroEquiv U h a Λ x i, (oneEquiv_d0 U h a Λ x i).symm.trans
      (congrFun (congrArg (oneEquiv U h a Λ) hx) i)⟩
  · intro hz
    choose x hx using fun i => (hi i).mp (congrFun hz i)
    obtain ⟨u, hu⟩ := (zeroEquiv U h a Λ).surjective x
    refine ⟨u, (oneEquiv U h a Λ).injective ?_⟩
    funext i
    rw [oneEquiv_d0, hu]
    exact hx i

/-- 定理D.3 の一次コホモロジーの有限直和分解。コピーの有限性と読み出しは
定理D.3、支持の単調性は構成16.8、診断係数環は定義16.1 による。 -/
def homologyEquiv : (diagram U h a).H Λ 1 ≃ₗ[Λ] (∀ i, (part U h a i).H Λ 1) :=
  ((classOf ((diagram U h a).complex Λ) 1).quotKerEquivOfSurjective
    (classOf_surjective _ _)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (ker_componentClasses U h a Λ)).trans
        ((componentClasses U h a Λ).quotKerEquivOfSurjective
          (componentClasses_surjective U h a Λ)))

/-- 定理D.3 の `homologyEquiv` の計算規則。閉元の類の各成分は
同じ支持上の制限の類である。 -/
theorem homologyEquiv_classOf
    (z : LinearMap.ker (((diagram U h a).complex Λ).d 1 (1+1)).hom) (i : I) :
    homologyEquiv U h a Λ (classOf ((diagram U h a).complex Λ) 1 z) i =
      classOf ((part U h a i).complex Λ) 1 (restrictCycle U h a Λ i z) := by
  let e := (classOf ((diagram U h a).complex Λ) 1).quotKerEquivOfSurjective
    (classOf_surjective _ _)
  have he : e.symm (classOf ((diagram U h a).complex Λ) 1 z) = Submodule.Quotient.mk z :=
    e.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  rw [homologyEquiv, LinearEquiv.trans_apply, he, LinearEquiv.trans_apply]
  exact congrFun (LinearMap.quotKerEquivOfSurjective_apply_mk
    (componentClasses U h a Λ) (componentClasses_surjective U h a Λ) z) i

end SHIGURE.Diagnostic.Copies
