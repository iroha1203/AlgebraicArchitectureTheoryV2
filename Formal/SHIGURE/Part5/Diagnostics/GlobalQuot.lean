import Formal.SHIGURE.Part5.Diagnostics.GlobalIso
import Formal.SHIGURE.Part5.Diagnostics.GlobalCoker

/-!
# 定理16.25　大域比較の余核と交差への射影

## Implementation notes

大域比較の余核は元の一次射の像で割る。蛇の補題を右端 p が単射の場合に使い、最後の余核だけを局所比較の逆によって Z に移す。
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

/-- 式(16.25a) の余核の包含。局所比較が同型でなくても射は定まる。 -/
abbrev includeQ := Snake.onLeft _ _ _ _ (P.compare_j Q k m ρ hm hs hv A B)

/-- 式(16.25a) の余核の包含は交差の零次の代表元を連結像に送る。 -/
theorem includeQ_mk (z : ((P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).complex k).homology 0) :
    P.includeQ Q k m ρ hm hs hv A B (Submodule.Quotient.mk (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ((P.delta k (ρ ⁻¹' A) (ρ ⁻¹' B) 0).hom z) := rfl

/-- 式(16.25a) の大域比較の余核から Z への射影。 -/
def projectZ : Coker (P.comparisonOne Q k m ρ hm hs hv (A ∪ B)) →ₗ[k] (P.lostSpace Q k m ρ hm hs hv A B) :=
  (P.pCoker Q k m ρ hm hs hv A B ha hb).toLinearMap.comp (Snake.onRight _ _ _ _ (P.compare_t Q k m ρ hm hs hv A B))

/-- 式(16.25a) の射影は両領域への制限を L の逆で戻し、粗側の差制限を取る。 -/
theorem projectZ_mk (x : ((P.part (ρ ⁻¹' (A ∪ B))).complex k).homology 1) :
    (P.projectZ Q k m ρ hm hs hv A B ha hb (Submodule.Quotient.mk x)).val =
      (Q.toMeet k A B 1).hom
        ((LinearEquiv.ofBijective (P.localMap k 1 Q m ρ hm hs hv A B).hom
          (P.local_bijective Q k m ρ hm hs hv A B ha hb)).symm
        ((P.toLocal k (ρ ⁻¹' A) (ρ ⁻¹' B) 1).hom x)) := rfl

include ha hb in
/-- 式(16.25a) の左端の単射性。 -/
theorem includeQ_injective : Function.Injective (P.includeQ Q k m ρ hm hs hv A B) :=
  Snake.onLeft_injective _ _ _ _ _ _ _ (Q.j_t_exact k A B)
    (P.j_injective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B))
    (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B) (P.pMap_injective Q k m ρ hm hs hv A B ha hb)

/-- 式(16.25a) の大域比較の余核での完全性。 -/
theorem includeQ_projectZ_exact :
    Function.Exact (P.includeQ Q k m ρ hm hs hv A B) (P.projectZ Q k m ρ hm hs hv A B ha hb) :=
  (Function.Injective.comp_exact_iff_exact (i := (P.pCoker Q k m ρ hm hs hv A B ha hb).toLinearMap)
    (P.pCoker Q k m ρ hm hs hv A B ha hb).injective).mpr
    (Snake.coker_exact _ _ _ _ _ _ _ (Q.t_surjective k A B)
      (P.j_t_exact k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_j Q k m ρ hm hs hv A B) (P.compare_t Q k m ρ hm hs hv A B))

/-- 式(16.25a) の Z への全射性。 -/
theorem projectZ_surjective : Function.Surjective (P.projectZ Q k m ρ hm hs hv A B ha hb) :=
  (P.pCoker Q k m ρ hm hs hv A B ha hb).surjective.comp
    (Snake.onRight_surjective _ _ _ _ (P.t_surjective k (ρ ⁻¹' A) (ρ ⁻¹' B)) (P.compare_t Q k m ρ hm hs hv A B))

end Area

end SHIGURE.Diagnostic.Gluing
