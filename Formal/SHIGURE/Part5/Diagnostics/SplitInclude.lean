import Formal.SHIGURE.Part5.Diagnostics.SplitTerms

/-!
# 定理16.25　余核の包含と核の同型の Law 値成分

## Implementation notes

式(16.25a) の二つの可換性を連結射から誘導した `j` の自然性に帰着する。
核の同型はその逆が `j` の制限なので、元の持ち上げを成分ごとに選ぶ必要がない。
-/

universe u v w i r
namespace SHIGURE.Diagnostic.Gluing
open Global Defect
namespace Area
variable {K M : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
    (P : Area K T I) (Q : Area M U I) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)

/-- 式(16.25a) の `includeQ` と成分射影の可換性。
§16.9 の体と命題16.2 の比較条件から従い、局所同型の仮定は不要。 -/
theorem coord_includeQ (l : I) (x : Coker (P.qMap Q k m ρ hm hs hv A B)) :
    P.cokerUCoord Q k m ρ hm hs hv A B l (P.includeQ Q k m ρ hm hs hv A B x) =
      (P.single l).includeQ (Q.single l) k m ρ hm hs (fun j => hv j.val) A B
        (P.cokerQCoord Q k m ρ hm hs hv A B l x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z => exact congrArg Submodule.Quotient.mk (P.coord_j k (ρ ⁻¹' A) (ρ ⁻¹' B) l z)

/-- 式(16.25a) の `unionKernel` と成分射影の可換性。
§16.9 の比較条件と定理16.25 の有限 Law 族および両領域の局所同型を仮定し、
各成分の局所同型は `comparisonOne_iff` で得る。 -/
theorem coord_unionKernel [Finite I]
    (ha : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv A))
    (hb : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv B))
    (l : I) (x : LinearMap.ker (P.comparisonOne Q k m ρ hm hs hv (A ∪ B))) :
    P.kerQCoord Q k m ρ hm hs hv A B l (P.unionKernel Q k m ρ hm hs hv A B ha hb x) =
      (P.single l).unionKernel (Q.single l) k m ρ hm hs (fun j => hv j.val) A B
        ((P.comparisonOne_iff Q k m ρ hm hs hv A).mp ha l)
        ((P.comparisonOne_iff Q k m ρ hm hs hv B).mp hb l)
        (P.kerUCoord Q k m ρ hm hs hv A B l x) := by
  rw [← LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [unionKernel_symm_val, kerMap_val, kerMap_val]
  let e := P.unionKernel Q k m ρ hm hs hv A B ha hb
  refine (Q.coord_j k A B l (e x).val).symm.trans ?_
  exact congrArg (fun z => (Q.part (A ∪ B)).coord k 1 l z.val) (e.symm_apply_apply x)

end Area

end SHIGURE.Diagnostic.Gluing
