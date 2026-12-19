import Formal.SHIGURE.Part5.Diagnostics.SplitTerms

/-!
# 定理16.25　余核列の射影と成分表示

## Implementation notes

式(16.25a) の射影は局所比較の逆に依存する。成分の比較の単射性により、その逆と成分射影の可換性を、元の比較の可換性に帰着する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect CategoryTheory.Limits
namespace Area
variable (P : Area K T I) (Q : Area M U I) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)
    (ha : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv A))
    (hb : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv B))
    [Finite I]

/-- 定理16.25 の局所比較の逆をラベル別に計算する。局所同型は有限族から導く。 -/
theorem local_inverse_select (l : I)
    (x : (((P.part (ρ ⁻¹' A)).complex k).homology 1 ⊞
      ((P.part (ρ ⁻¹' B)).complex k).homology 1 : ModuleCat.{max i u r} k)) :
    (Q.localSelect k A B 1 l).hom
      ((LinearEquiv.ofBijective (P.localMap k 1 Q m ρ hm hs hv A B).hom
        (P.local_bijective Q k m ρ hm hs hv A B ha hb)).symm x) =
      (LinearEquiv.ofBijective ((P.single l).localMap k 1 (Q.single l) m ρ hm hs (fun j => hv j.val) A B).hom
        ((P.single l).local_bijective (Q.single l) k m ρ hm hs (fun j => hv j.val) A B
        ((P.comparisonOne_iff Q k m ρ hm hs hv A).mp ha l)
        ((P.comparisonOne_iff Q k m ρ hm hs hv B).mp hb l))).symm ((P.localSelect k (ρ ⁻¹' A) (ρ ⁻¹' B) 1 l).hom x) := by
  apply (LinearEquiv.ofBijective ((P.single l).localMap k 1 (Q.single l) m ρ hm hs (fun j => hv j.val) A B).hom
    ((P.single l).local_bijective (Q.single l) k m ρ hm hs (fun j => hv j.val) A B
        ((P.comparisonOne_iff Q k m ρ hm hs hv A).mp ha l)
        ((P.comparisonOne_iff Q k m ρ hm hs hv B).mp hb l))).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom (P.local_select Q k m ρ hm hs hv A B 1 l)
      ((LinearEquiv.ofBijective (P.localMap k 1 Q m ρ hm hs hv A B).hom
        (P.local_bijective Q k m ρ hm hs hv A B ha hb)).symm x)).symm.trans
    (congrArg (P.localSelect k (ρ ⁻¹' A) (ρ ⁻¹' B) 1 l).hom
      ((LinearEquiv.ofBijective (P.localMap k 1 Q m ρ hm hs hv A B).hom
        (P.local_bijective Q k m ρ hm hs hv A B ha hb)).apply_symm_apply x))

/-- 式(16.25a) の Z への射影は各成分の射影の有限直和。 -/
theorem coord_projectZ (l : I) (x : Coker (P.comparisonOne Q k m ρ hm hs hv (A ∪ B))) :
    P.lostCoord Q k m ρ hm hs hv A B l (P.projectZ Q k m ρ hm hs hv A B ha hb x) =
      (P.single l).projectZ (Q.single l) k m ρ hm hs (fun j => hv j.val) A B
        ((P.comparisonOne_iff Q k m ρ hm hs hv A).mp ha l)
        ((P.comparisonOne_iff Q k m ρ hm hs hv B).mp hb l)
        (P.cokerUCoord Q k m ρ hm hs hv A B l x) := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (P.comparisonOne Q k m ρ hm hs hv (A ∪ B)).range x
  apply Subtype.ext
  have h := Q.coord_diff k A B 1 l
      ((LinearEquiv.ofBijective (P.localMap k 1 Q m ρ hm hs hv A B).hom
        (P.local_bijective Q k m ρ hm hs hv A B ha hb)).symm ((P.toLocal k (ρ ⁻¹' A) (ρ ⁻¹' B) 1).hom y))
  rw [P.local_inverse_select Q k m ρ hm hs hv A B ha hb] at h
  have e := ConcreteCategory.congr_hom (P.toLocal_select k (ρ ⁻¹' A) (ρ ⁻¹' B) 1 l) y
  exact h.trans (congrArg (((Q.single l).toMeet k A B 1).hom)
    (congrArg (LinearEquiv.ofBijective ((P.single l).localMap k 1 (Q.single l) m ρ hm hs (fun j => hv j.val) A B).hom
        ((P.single l).local_bijective (Q.single l) k m ρ hm hs (fun j => hv j.val) A B
        ((P.comparisonOne_iff Q k m ρ hm hs hv A).mp ha l)
        ((P.comparisonOne_iff Q k m ρ hm hs hv B).mp hb l))).symm e))

end Area

end SHIGURE.Diagnostic.Gluing
