import Formal.SHIGURE.Part5.Diagnostics.GlobalArea
import Formal.SHIGURE.Part5.Diagnostics.GlobalLost

/-!
# 定理16.25　短完全列の比較

## Implementation notes

交差に誘導される比較を、式(16.24b) の可換性で零次の余核と一次の核へそれぞれ移す。核に移した写像の単射性だけに局所の同型性が必要となる。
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

open CategoryTheory.Limits

/-- 定理16.25 の T。任意の一領域で比較の一次を取る。 -/
abbrev comparisonOne := (homologyMap (P.partMap Q k m ρ hm hs hv A) 1).hom

/-- 定理16.25 の零次と一次で共通の差制限の可換式。 -/
theorem compare_diff (n : ℤ)
    (x : (((Q.part A).complex k).homology n ⊞ ((Q.part B).complex k).homology n : ModuleCat.{max i u r} k)) :
    (homologyMap (P.meetMap Q k m ρ hm hs hv A B) n).hom ((Q.toMeet k A B n).hom x) =
      (P.toMeet k (ρ ⁻¹' A) (ρ ⁻¹' B) n).hom ((P.localMap k n Q m ρ hm hs hv A B).hom x) :=
  ConcreteCategory.congr_hom (P.toMeet_natural k n Q m ρ hm hs hv A B) x

/-- 定理16.25 の零次の余核の比較 q。 -/
abbrev qMap := quotMap _ _ _ _ (P.compare_diff Q k m ρ hm hs hv A B 0)

/-- 定理16.25 の一次の核の比較 p。 -/
abbrev pMap := kerMap _ _ _ _ (P.compare_diff Q k m ρ hm hs hv A B 1)

/-- 定理16.25 の交差の一次で失われる部分空間 Z。 -/
abbrev lostSpace := lost (Q.toMeet k A B 1).hom (homologyMap (P.meetMap Q k m ρ hm hs hv A B) 1).hom

/-- 定理16.25 の q の代表元上での公式。 -/
theorem qMap_mk (x : ((Q.meet A B).complex k).homology 0) :
    P.qMap Q k m ρ hm hs hv A B (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((homologyMap (P.meetMap Q k m ρ hm hs hv A B) 0).hom x) := rfl

/-- 定理16.25 の p は局所比較の直和の制限。 -/
theorem pMap_val (x : Q.PSpace k A B) :
    (P.pMap Q k m ρ hm hs hv A B x).val = (P.localMap k 1 Q m ρ hm hs hv A B).hom x := rfl

/-- 定理16.25 の短完全列の左の可換式。連結射の自然性を余核で使う。 -/
theorem compare_j (z : Q.QSpace k A B) :
    P.comparisonOne Q k m ρ hm hs hv (A ∪ B) (Q.j k A B z) =
      P.j k (ρ ⁻¹' A) (ρ ⁻¹' B) (P.qMap Q k m ρ hm hs hv A B z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ x => exact ConcreteCategory.congr_hom (P.delta_natural k 0 Q m ρ hm hs hv A B) x

/-- 定理16.25 の短完全列の右の可換式。制限の自然性を核で使う。 -/
theorem compare_t (x : ((Q.part (A ∪ B)).complex k).homology 1) :
    P.pMap Q k m ρ hm hs hv A B (Q.t k A B x) =
      P.t k (ρ ⁻¹' A) (ρ ⁻¹' B) (P.comparisonOne Q k m ρ hm hs hv (A ∪ B) x) :=
  Subtype.ext (ConcreteCategory.congr_hom (P.toLocal_natural k 1 Q m ρ hm hs hv A B) x)

end Area

end SHIGURE.Diagnostic.Gluing
