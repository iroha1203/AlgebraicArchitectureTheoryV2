import Formal.SHIGURE.Part5.Operations.CoverChartEquiv

/-!
# 構成16.12　アフィン制限と原点表示の差

## Implementation notes

状態の制限は層の実際の制限写像を原点表示に移す。辺の向きごとに別の写像を定義すると、層の制限との比較を改めて構成する必要がある。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K)
variable {A B C : Region (star K)}

/-- 構成16.12 の交差の包含による実際の状態の制限。 -/
def localRes (i : A ≤ B) : States K ξ (regionOpen K B) → States K ξ (regionOpen K A) :=
  (stateSheaf K ξ).presheaf.map (homOfLE (show regionOpen K A ≤ regionOpen K B from i)).op

/-- 構成16.12 の交差の制限で値が保たれる。 -/
theorem localRes_apply (i : A ≤ B) (p : States K ξ (regionOpen K B)) (x : regionOpen K A) :
    stateAt K ξ (localRes K ξ i p) x = stateAt K ξ p ⟨x.val,i x.property⟩ := rfl

/-- 構成16.12 の原点表示での状態の制限。 -/
def affineRes (h : Simple K) (i : A ≤ B) (q : sections (starCoeff K M) B) :
    sections (starCoeff K M) A :=
  (chart K ξ h A).symm (localRes K ξ i (chart K ξ h B q))

/-- 構成16.12 のアフィン制限を切断に戻すと層の制限と一致する。 -/
theorem chart_affineRes (i : A ≤ B) (q : sections (starCoeff K M) B) :
    chart K ξ h A (affineRes K ξ h i q) = localRes K ξ i (chart K ξ h B q) :=
  Equiv.apply_symm_apply _ _

/-- 構成16.12 で非空な交差への実際の制限は原点の移動量の差を足す。 -/
theorem affineRes_apply (i : A ≤ B) (q : sections (starCoeff K M) B)
    (x : K.V ⊕ K.E) (hx : x ∈ A.val) :
    affineRes K ξ h i q ⟨⟨x,hx⟩⟩ =
      q ⟨⟨x,i hx⟩⟩ + offset K ξ B x - offset K ξ A x := by
  apply eq_sub_iff_add_eq.mpr
  exact ((chart_apply K ξ h A _ ⟨x,hx⟩).symm.trans
    (congrArg (fun p => stateAt K ξ p ⟨x,hx⟩) (chart_affineRes K ξ h i q))).trans
    (chart_apply K ξ h B q ⟨x,i hx⟩)

/-- 構成16.12 のアフィン制限は恒等包含で恒等写像となる。 -/
theorem affineRes_id (q : sections (starCoeff K M) B) :
    affineRes K ξ h le_rfl q = q := by
  apply (chart K ξ h B).injective
  rw [chart_affineRes]
  rfl

/-- 構成16.12 のアフィン制限の合成は層の制限の合成と整合する。 -/
theorem affineRes_comp (i : A ≤ B) (j : B ≤ C) (q : sections (starCoeff K M) C) :
    affineRes K ξ h i (affineRes K ξ h j q) = affineRes K ξ h (i.trans j) q := by
  apply (chart K ξ h A).injective
  rw [chart_affineRes,chart_affineRes,chart_affineRes]
  rfl

end SHIGURE.Diagnostic.Operation
