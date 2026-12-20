import Formal.SHIGURE.Part5.Geometry.JumpVisible
import Formal.SHIGURE.Part5.Geometry.JumpMap
import Formal.SHIGURE.Part5.Geometry.JumpValues

/-!
# 例16.11　減少例の対角写像と差

## Implementation notes

命題16.10 の和・二領域・実セル交差の四つの三角形に同じ巡回順を使う。
定理16.24 のコホモロジー直和を加群圏の双積の二射影で積に移してから
各成分の周期を取る。抽象的な階数だけでは二つの制限の符号が決まらない。
係数は定義16.1 の任意の可換環とし、差が非零であることにだけ 1 ≠ 0 を使う。
二領域の写像の座標式は同じ領域を二度並べても成立する。合流前の診断と
直和を同定する段階で t ≠ 0 を使い、二つの値ラベルを区別する。
合流後の診断を和集合と同定するときも、同じ向きの周期で対応させる。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SHIGURE.Diagnostic.Gluing

noncomputable section
universe u v r
namespace SHIGURE.Diagnostic.Jump

section Coordinates

variable {K : Cells} {T I : Type*} (P : Area K T I)
    (Λ : Type r) [CommRing Λ] (A B : Set T) (n : ℤ)

/-- 例16.11 の座標計算の補題。定理16.24 の和からの写像を
任意の次数で二つの制限の誘導射に分ける。 -/
theorem toLocal_prod (x : ((P.part (A ∪ B)).complex Λ).homology n) :
    (ModuleCat.biprodIsoProd _ _).toLinearEquiv (P.toLocal Λ A B n x) =
      (homologyMap (P.res Λ (show A ⊆ A ∪ B from Set.subset_union_left)) n x,
       homologyMap (P.res Λ (show B ⊆ A ∪ B from Set.subset_union_right)) n x) := by
  rw [Area.toLocal_eq]
  exact Prod.ext (ConcreteCategory.congr_hom (biprod.lift_fst _ _) x)
    (ConcreteCategory.congr_hom (biprod.lift_snd _ _) x)

/-- 例16.11 の座標計算の補題。定理16.24 の交差への誘導射における
差の向きは第一の制限から第二の制限を引く順である。 -/
theorem toMeet_sub (z : (((P.part A).complex Λ).homology n ⊞
    ((P.part B).complex Λ).homology n : ModuleCat Λ)) :
    P.toMeet Λ A B n z =
      homologyMap (P.fstRes Λ A B) n ((ModuleCat.biprodIsoProd _ _).toLinearEquiv z).1 -
      homologyMap (P.sndRes Λ A B) n ((ModuleCat.biprodIsoProd _ _).toLinearEquiv z).2 := by
  rw [Area.toMeet_eq, biprod.desc_eq, sub_eq_add_neg]
  rfl

end Coordinates

section Triangle

variable {T : Type u} (P : Area Triangle.cells T Unit) (Λ : Type r) [CommRing Λ]
    (A B : Set T) (hA : Full (P.part A) ()) (hB : Full (P.part B) ())

/-- 例16.11 の合流前の二成分の周期座標。両領域で全辺が見えるときの直和同型。 -/
def localPeriodEquiv :
    (((P.part A).complex Λ).homology 1 ⊞ ((P.part B).complex Λ).homology 1 : ModuleCat Λ)
      ≃ₗ[Λ] Λ × Λ :=
  (ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans
    ((unitPeriodEquiv _ Λ hA).prodCongr (unitPeriodEquiv _ Λ hB))

/-- 例16.11 の二成分の周期座標を、命題16.10 の直和の射影から計算する。 -/
theorem localPeriodEquiv_apply (z : (((P.part A).complex Λ).homology 1 ⊞
    ((P.part B).complex Λ).homology 1 : ModuleCat Λ)) :
    localPeriodEquiv P Λ A B hA hB z =
      (unitPeriodEquiv _ Λ hA ((ModuleCat.biprodIsoProd _ _).toLinearEquiv z).1,
       unitPeriodEquiv _ Λ hB ((ModuleCat.biprodIsoProd _ _).toLinearEquiv z).2) := rfl

/-- 例16.11 の対角写像の補題。和と両領域が全辺を持つ場合の各制限は周期を保つ。 -/
theorem localPeriodEquiv_toLocal (hU : Full (P.part (A ∪ B)) ())
    (x : ((P.part (A ∪ B)).complex Λ).homology 1) :
    localPeriodEquiv P Λ A B hA hB (P.toLocal Λ A B 1 x) =
      (unitPeriodEquiv _ Λ hU x, unitPeriodEquiv _ Λ hU x) := by
  rw [localPeriodEquiv_apply, toLocal_prod]
  exact Prod.ext (unitPeriodEquiv_res P Λ _ hA hU x) (unitPeriodEquiv_res P Λ _ hB hU x)

/-- 例16.11 の差写像の補題。両領域と実セル交差が全辺を持つとき、
命題16.10 の差制限の周期は二つの周期の差になる。 -/
theorem unitPeriodEquiv_toMeet (hI : Full (P.meet A B) ())
    (z : (((P.part A).complex Λ).homology 1 ⊞ ((P.part B).complex Λ).homology 1 : ModuleCat Λ)) :
    unitPeriodEquiv _ Λ hI (P.toMeet Λ A B 1 z) =
      (localPeriodEquiv P Λ A B hA hB z).1 - (localPeriodEquiv P Λ A B hA hB z).2 := by
  rw [toMeet_sub, map_sub, localPeriodEquiv_apply,
    unitPeriodEquiv_fstRes P Λ A B hI hA, unitPeriodEquiv_sndRes P Λ A B hI hB]

end Triangle

variable {W : Type v} [Zero W] (t : W) (Λ : Type r) [CommRing Λ]

/-- 例16.11 の二つの領域の周期を、原始定数と台帳の係数の順に並べる。
非零点ではこれらが合流前の異なる値の二成分になる。 -/
abbrev fallLocalEquiv :=
  localPeriodEquiv (fallArea t) Λ (fallRegion t false) (fallRegion t true)
    (full_fall_part t false) (full_fall_part t true)

/-- 例16.11 の減少例の H¹(r) は対角写像。各辺の二つの Source により、
原始定数の領域にも台帳の係数の領域にも同じ周期を制限する。 -/
theorem fall_toLocal_diagonal
    (x : (((fallArea t).part (fallRegion t false ∪ fallRegion t true)).complex Λ).homology 1) :
    fallLocalEquiv t Λ ((fallArea t).toLocal Λ (fallRegion t false) (fallRegion t true) 1 x) =
      (unitPeriodEquiv _ Λ (full_fall_union t) x, unitPeriodEquiv _ Λ (full_fall_union t) x) :=
  localPeriodEquiv_toLocal _ Λ _ _ (full_fall_part t false) (full_fall_part t true)
    (full_fall_union t) x

/-- 例16.11 の減少例の H¹(ρ) は周期の差。各辺が実セル交差にも残ることを使う。 -/
theorem fall_toMeet_sub
    (z : ((((fallArea t).part (fallRegion t false)).complex Λ).homology 1 ⊞
      (((fallArea t).part (fallRegion t true)).complex Λ).homology 1 : ModuleCat Λ)) :
    unitPeriodEquiv _ Λ (full_fall_meet t)
        ((fallArea t).toMeet Λ (fallRegion t false) (fallRegion t true) 1 z) =
      (fallLocalEquiv t Λ z).1 - (fallLocalEquiv t Λ z).2 :=
  unitPeriodEquiv_toMeet _ Λ _ _ (full_fall_part t false) (full_fall_part t true)
    (full_fall_meet t) z

/-- 例16.11 の減少例の H¹(ρ) は非自明な診断係数環で非零。
原始定数側だけに周期 1 を置くと、交差で 1 が得られる。 -/
theorem fall_toMeet_ne_zero [Nontrivial Λ] :
    (fallArea t).toMeet Λ (fallRegion t false) (fallRegion t true) 1 ≠ 0 := by
  intro h
  have e := fall_toMeet_sub t Λ ((fallLocalEquiv t Λ).symm (1,0))
  rw [h, LinearEquiv.apply_symm_apply] at e
  change unitPeriodEquiv _ Λ (full_fall_meet t) 0 = (1 : Λ) - 0 at e
  rw [map_zero, sub_zero] at e
  exact zero_ne_one e

/-- 例16.11 の非零点の診断と命題16.10 の局所項を同定する。
二つの異なる実現値で周期を取り、原始定数から順に各領域へ移す。 -/
def fallSplit (ht : t ≠ 0) : (diagram (falling t)).H Λ 1 ≃ₗ[Λ]
    ((((fallArea t).part (fallRegion t false)).complex Λ).homology 1 ⊞
      (((fallArea t).part (fallRegion t true)).complex Λ).homology 1 : ModuleCat Λ) :=
  (fallNonzero t Λ ht).trans ((LinearEquiv.funCongrLeft Λ Λ finTwoEquiv).trans
    ((LinearEquiv.finTwoArrow Λ Λ).trans (fallLocalEquiv t Λ).symm))

/-- 例16.11 の非零点で `fallSplit` は診断の各ラベルの周期を保つ。 -/
theorem fallSplit_apply (ht : t ≠ 0) (x : (diagram (falling t)).H Λ 1) :
    fallLocalEquiv t Λ (fallSplit t Λ ht x) =
      (fallNonzero t Λ ht x false, fallNonzero t Λ ht x true) :=
  (fallLocalEquiv t Λ).apply_symm_apply _

/-- 例16.11 の非零点の二つの診断ラベルが持つ周期の差を、
命題16.10 の H¹(ρ) が取り出す。 -/
theorem fall_toMeet_split (ht : t ≠ 0) (x : (diagram (falling t)).H Λ 1) :
    unitPeriodEquiv _ Λ (full_fall_meet t)
        ((fallArea t).toMeet Λ (fallRegion t false) (fallRegion t true) 1
          (fallSplit t Λ ht x)) =
      periodEquiv (ofInput (diagram (falling t))) Λ x (fallEquiv t ht false) -
      periodEquiv (ofInput (diagram (falling t))) Λ x (fallEquiv t ht true) := by
  rw [fall_toMeet_sub, fallSplit_apply, fallNonzero_apply, fallNonzero_apply]

/-- 例16.11 の零点の唯一の周期を命題16.10 の和集合の周期と同定する。 -/
def fallMerged : (diagram (falling (0 : W))).H Λ 1 ≃ₗ[Λ]
    (((fallArea t).part (fallRegion t false ∪ fallRegion t true)).complex Λ).homology 1 :=
  (fallZero (0 : W) Λ rfl).trans (unitPeriodEquiv _ Λ (full_fall_union t)).symm

/-- 例16.11 の零点で `fallMerged` は唯一の実現値での周期を保つ。 -/
theorem fallMerged_apply (x : (diagram (falling (0 : W))).H Λ 1) :
    unitPeriodEquiv _ Λ (full_fall_union t) (fallMerged t Λ x) =
      fallZero (0 : W) Λ rfl x :=
  (unitPeriodEquiv _ Λ (full_fall_union t)).apply_symm_apply _

/-- 例16.11 の減少例。非零点の実際の二つの診断ラベルで、零点の診断から
命題16.10 の H¹(r) を経た類の座標はいずれも元の周期になる。 -/
theorem fall_toLocal_merged (ht : t ≠ 0) (x : (diagram (falling (0 : W))).H Λ 1) (c : Bool) :
    fallNonzero t Λ ht ((fallSplit t Λ ht).symm
      ((fallArea t).toLocal Λ (fallRegion t false) (fallRegion t true) 1 (fallMerged t Λ x))) c =
        fallZero (0 : W) Λ rfl x := by
  have e := fallSplit_apply t Λ ht ((fallSplit t Λ ht).symm
    ((fallArea t).toLocal Λ (fallRegion t false) (fallRegion t true) 1 (fallMerged t Λ x)))
  rw [LinearEquiv.apply_symm_apply, fall_toLocal_diagonal, fallMerged_apply] at e
  cases c
  · exact congrArg Prod.fst e.symm
  · exact congrArg Prod.snd e.symm

end SHIGURE.Diagnostic.Jump
