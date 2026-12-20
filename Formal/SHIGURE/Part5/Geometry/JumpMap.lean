import Formal.SHIGURE.Part5.Geometry.JumpHomology
import Formal.SHIGURE.Part5.Diagnostics.GlueCoords
import Formal.SHIGURE.Part5.Diagnostics.GlueRow

/-!
# 例16.11　一次コホモロジーの一周和と制限写像

## Implementation notes

命題16.10 の各制限は、元の三角形で辺番号を保つ定理16.24 の比較である。
そこで実セル交差と各領域で支持点の型が異なることを許し、代表元で一周和を比較する。
一つの値ブロックでは唯一の座標で評価する。各領域で基底を別に選ぶと、
対角写像と差の符号を読み取るために基底の比較がさらに必要になる。
-/

open CategoryTheory HomologicalComplex
open SHIGURE.Diagnostic.Gluing
noncomputable section
universe u v w r
namespace SHIGURE.Diagnostic.Jump

variable {T : Type u} {U : Type v}

section

variable {I : Type w} (P : Area Triangle.cells T I) (Q : Area Triangle.cells U I)
    (Λ : Type r) [CommRing Λ]

/-- 例16.11 の `toClass` の自然性。面なし三角形の領域系の間の任意の複体射について、
定義16.1 の閉元の比較を辺関数の比較で計算する。 -/
theorem homologyMap_toClass (F : Q.complex Λ ⟶ P.complex Λ) (z : Family.C1 Q.cells Λ) :
    homologyMap F 1 (toClass Q Λ z) = toClass P Λ (F.f 1 z) := by
  rw [toClass_apply, homologyMap_classOf, toClass_apply]
  apply congrArg (classOf (P.complex Λ) 1)
  exact Subtype.ext (mapCocycle_val F 1 (closed Q Λ z))

/-- 例16.11 の `periodEquiv` の自然性。命題16.2 の支持と値を保つ写像で
辺番号を固定すると、両側で三辺が見えるラベルの一周和が一致する。 -/
theorem periodEquiv_map (ρ : T → U)
    (hs : (CellMap.identity Triangle.cells).MapsSupport ρ P.support Q.support)
    (hv : ∀ i, Set.MapsTo ρ (P.values i) (Q.values i))
    (i : I) (hP : Full P i) (hQ : Full Q i) (x : (Q.complex Λ).homology 1) :
    periodEquiv P Λ (homologyMap (P.map Q Λ (CellMap.identity Triangle.cells) ρ
      (CellMap.compatible_identity Triangle.cells) hs hv) 1 x) ⟨i,hP⟩ =
        periodEquiv Q Λ x ⟨i,hQ⟩ := by
  obtain ⟨z, rfl⟩ := toClass_surjective Q Λ x
  rw [homologyMap_toClass P Q Λ, periodEquiv_apply, periodEquiv_apply,
    period_apply, period_apply]
  exact Finset.sum_congr rfl fun j _ =>
    P.map_one_apply Q Λ ρ hs hv z i (edge P hP j) (edge Q hQ j) rfl

end

variable (P : Area Triangle.cells T Unit) (Λ : Type r) [CommRing Λ]

/-- 例16.11 の一つの値ブロックで三辺が見えるときの同型。
定義16.1 の係数環上で `periodEquiv` の唯一の座標を取る。 -/
def unitPeriodEquiv (h : Full P ()) : (P.complex Λ).homology 1 ≃ₗ[Λ] Λ :=
  letI : Unique {i // Full P i} := ⟨⟨⟨(),h⟩⟩, fun _ => Subsingleton.elim _ _⟩
  (periodEquiv P Λ).trans (LinearEquiv.funUnique _ Λ Λ)

/-- 例16.11 の `unitPeriodEquiv` の評価は全辺可視の唯一のラベルでの評価。 -/
theorem unitPeriodEquiv_apply (h : Full P ()) (x : (P.complex Λ).homology 1) :
    unitPeriodEquiv P Λ h x = periodEquiv P Λ x ⟨(),h⟩ := rfl

/-- 例16.11 の `unitPeriodEquiv` の代表元公式。全辺可視なので構成16.2a の向きで足せる。 -/
theorem unitPeriodEquiv_toClass (h : Full P ()) (z : Family.C1 P.cells Λ) :
    unitPeriodEquiv P Λ h (toClass P Λ z) = ∑ j, z () (edge P h j) := by
  rw [unitPeriodEquiv_apply, periodEquiv_apply, period_apply]

/-- 例16.11 の命題16.10 の左右の領域への制限。両側で三辺が見えるとき一周和が一致する。 -/
theorem unitPeriodEquiv_res {C D : Set T} (h : C ⊆ D)
    (hC : Full (P.part C) ()) (hD : Full (P.part D) ())
    (x : ((P.part D).complex Λ).homology 1) :
    unitPeriodEquiv (P.part C) Λ hC (homologyMap (P.res Λ h) 1 x) =
      unitPeriodEquiv (P.part D) Λ hD x := by
  rw [Area.res_eq]
  exact periodEquiv_map (P.part C) (P.part D) Λ id ((CellMap.maps_identity P.support).restrict h)
    (fun i => Set.mapsTo_id (P.values i)) () hC hD x

variable (A B : Set T)

/-- 例16.11 の減少例で、交差と第一領域がともに全辺を持つときの第一制限の周期。 -/
theorem unitPeriodEquiv_fstRes (hI : Full (P.meet A B) ()) (hA : Full (P.part A) ())
    (x : ((P.part A).complex Λ).homology 1) :
    unitPeriodEquiv (P.meet A B) Λ hI (homologyMap (P.fstRes Λ A B) 1 x) =
      unitPeriodEquiv (P.part A) Λ hA x := by
  rw [Area.fstRes_eq]
  exact periodEquiv_map (P.meet A B) (P.part A) Λ Prod.fst (P.fst_support A B)
    (fun _ _ h => h.1) () hI hA x

/-- 例16.11 の減少例で、交差と第二領域がともに全辺を持つときの第二制限の周期。 -/
theorem unitPeriodEquiv_sndRes (hI : Full (P.meet A B) ()) (hB : Full (P.part B) ())
    (x : ((P.part B).complex Λ).homology 1) :
    unitPeriodEquiv (P.meet A B) Λ hI (homologyMap (P.sndRes Λ A B) 1 x) =
      unitPeriodEquiv (P.part B) Λ hB x := by
  rw [Area.sndRes_eq]
  exact periodEquiv_map (P.meet A B) (P.part B) Λ Prod.snd (P.snd_support A B)
    (fun _ _ h => h.2) () hI hB x

end SHIGURE.Diagnostic.Jump
