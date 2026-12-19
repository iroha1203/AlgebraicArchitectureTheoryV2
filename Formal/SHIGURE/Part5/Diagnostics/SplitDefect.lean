import Formal.SHIGURE.Part5.Diagnostics.SplitLaw
import Formal.SHIGURE.Part5.Diagnostics.SplitTerms

/-!
# 定理16.25　Law 族の一次比較の欠損と成分の欠損の和

## Implementation notes

式(16.25a) の大域比較の核と余核をそれぞれ成分に分解し、有限直和の次元を取る。
この方法なら局所同型を使う欠損公式を経由せず、任意の粗領域で加法性が得られる。
単一ラベルの複体から可視セル複体への移行には `single_compare` の可換性を使う。
-/

universe u v w i r
namespace SHIGURE.Diagnostic.Gluing
open HomologicalComplex Global Defect

/-- 定理16.25 の有限直和に対する `defect` の補題。
射影の可換性と座標の全単射性は `Area.coord_one`, `Area.coord_bijective` から、
各成分の有限次元性は `Area.finite_part` から得る。 -/
private theorem defect_eq_sum_of_coords {k I A B : Type*} {C D : I → Type*}
    [Field k] [Fintype I] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [∀ l, AddCommGroup (C l)] [∀ l, Module k (C l)]
    [∀ l, AddCommGroup (D l)] [∀ l, Module k (D l)]
    (f : A →ₗ[k] B) (g : ∀ l, C l →ₗ[k] D l)
    (π : ∀ l, A →ₗ[k] C l) (σ : ∀ l, B →ₗ[k] D l)
    (h : ∀ l x, σ l (f x) = g l (π l x))
    (ha : Function.Bijective (LinearMap.pi π)) (hb : Function.Bijective (LinearMap.pi σ))
    (hc : ∀ l, FiniteDimensional k (C l)) (hd : ∀ l, FiniteDimensional k (D l)) :
    defect f = ∑ l, defect (g l) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact (LinearEquiv.ofBijective _ (kerMap_pi_bijective f g π σ h ha hb)).finrank_eq.trans
      (Module.finrank_pi_fintype k)
  · rw [Prod.snd_sum]
    exact (LinearEquiv.ofBijective _ (quotMap_pi_bijective f g π σ h ha hb)).finrank_eq.trans
      (Module.finrank_pi_fintype k)

/-- 定理16.25 末尾の Law 値成分別適用による欠損の加法性。
§16.9 の体と粗領域、命題16.2 の reading の整合性・セル写像の適合性・支持の保存を使う。
ラベルの有限性は定義16.1 の入力から `Input.finite_labels` で得る。 -/
theorem lawOne_defect_eq_sum {K M : Cells.{u}} {T : Type v} {U : Type w}
    {S L : Type i} {W : L → Type*} {D : ReadingData S L W}
    (P : Input D K T) (Q : Input D M U) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support) (X : Set U) :
    letI := P.finite_labels
    letI := Fintype.ofFinite (Label D.value)
    defect (lawOne P Q k m ρ hq hm hs X) =
      ∑ l, defect (homologyMap (cellComparison P Q k m ρ hq hm hs l X) 1).hom := by
  letI := P.finite_labels
  letI := Fintype.ofFinite (Label D.value)
  refine (defect_eq_sum_of_coords _ _ _ _
    ((ofInput P).coord_one (ofInput Q) k m ρ hm hs (P.maps_label Q ρ hq) X)
    (((ofInput Q).part X).coord_bijective k 1)
    (((ofInput P).part (ρ ⁻¹' X)).coord_bijective k 1)
    (fun l => ((ofInput Q).single l).finite_part k X)
    (fun l => ((ofInput P).single l).finite_part k (ρ ⁻¹' X))).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Global.defect_congr _ _ (((ofInput Q).part X).singleEquiv k l)
    (((ofInput P).part (ρ ⁻¹' X)).singleEquiv k l) (single_compare P Q k m ρ hq hm hs l X)

end SHIGURE.Diagnostic.Gluing
