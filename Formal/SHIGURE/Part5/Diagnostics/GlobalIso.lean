import Formal.SHIGURE.Part5.Diagnostics.GlobalLocal
import Formal.SHIGURE.Part5.Diagnostics.GlobalKernel

/-!
# 定理16.25　局所同型と大域比較の核

## Implementation notes

二つの比較を圏の同型に移してから直和を取る。局所の次元比較だけでは逆写像が得られないため、与えられた比較そのものを使う。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect
namespace Area
variable (P : Area K T I) (Q : Area M U I) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)
    (ha : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv A))
    (hb : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv B))

include ha hb in
/-- 定理16.25 の局所比較の直和 L は同型。 -/
theorem local_bijective : Function.Bijective (P.localMap k 1 Q m ρ hm hs hv A B).hom := by
  haveI : IsIso (homologyMap (P.partMap Q k m ρ hm hs hv A) 1) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ha
  haveI : IsIso (homologyMap (P.partMap Q k m ρ hm hs hv B) 1) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  let e := Limits.biprod.mapIso (asIso (homologyMap (P.partMap Q k m ρ hm hs hv A) 1))
    (asIso (homologyMap (P.partMap Q k m ρ hm hs hv B) 1))
  exact e.toLinearEquiv.bijective

include ha hb in
/-- 定理16.25 の一次差制限の核の比較は単射。 -/
theorem pMap_injective : Function.Injective (P.pMap Q k m ρ hm hs hv A B) :=
  kerMap_injective _ _ _ _ (P.compare_diff Q k m ρ hm hs hv A B 1) (P.local_bijective Q k m ρ hm hs hv A B ha hb)

/-- 定理16.25 の p の余核と Z の同型。 -/
abbrev pCoker := lostEquiv _ _ _ _ (P.compare_diff Q k m ρ hm hs hv A B 1) (P.local_bijective Q k m ρ hm hs hv A B ha hb)

/-- 式(16.25a) の核の同型。 -/
def unionKernel : LinearMap.ker (P.comparisonOne Q k m ρ hm hs hv (A ∪ B)) ≃ₗ[k]
    LinearMap.ker (P.qMap Q k m ρ hm hs hv A B) :=
  Snake.kernelEquiv _ _ _ _ _ _ _ (Q.j_injective k A B) (Q.j_t_exact k A B)
    (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B)
    (P.pMap_injective Q k m ρ hm hs hv A B ha hb)

/-- 式(16.25a) の核の同型の逆は連結射を誘導した写像である。 -/
theorem unionKernel_symm_val (x : LinearMap.ker (P.qMap Q k m ρ hm hs hv A B)) :
    ((P.unionKernel Q k m ρ hm hs hv A B ha hb).symm x).val = Q.j k A B x := rfl

end Area

end SHIGURE.Diagnostic.Gluing
