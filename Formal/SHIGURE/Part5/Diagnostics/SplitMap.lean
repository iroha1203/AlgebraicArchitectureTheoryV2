import Formal.SHIGURE.Part5.Diagnostics.SplitSpaces

/-!
# 定理16.25　比較の局所同型と成分の局所同型

## Implementation notes

命題16.2 の制限と比較の可換性を任意の領域と交差の両方に適用する。各局所写像の全単射性は、ラベルの有限性の下で、成分別の全単射性から復元できる。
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

/-- 定理16.25 の一領域の比較と成分射影の可換性。 -/
theorem part_select (n : ℤ) (l : I) :
    homologyMap (P.partMap Q k m ρ hm hs hv A) n ≫ homologyMap ((P.part (ρ ⁻¹' A)).select k l) n =
    homologyMap ((Q.part A).select k l) n ≫ homologyMap ((P.single l).partMap (Q.single l) k m ρ hm hs (fun j => hv j.val) A) n := by
  rw [← homologyMap_comp, ← homologyMap_comp, partMap_eq, map_select]
  rfl

/-- 定理16.25 の一次比較をラベル成分で計算する。 -/
theorem coord_one (l : I) (x : ((Q.part A).complex k).homology 1) :
    (P.part (ρ ⁻¹' A)).coord k 1 l (P.comparisonOne Q k m ρ hm hs hv A x) =
      (P.single l).comparisonOne (Q.single l) k m ρ hm hs (fun j => hv j.val) A ((Q.part A).coord k 1 l x) :=
  ConcreteCategory.congr_hom (P.part_select Q k m ρ hm hs hv A 1 l) x

/-- 定理16.25 の有限ラベル族の一次同型と各ラベルの一次同型は同値。 -/
theorem comparisonOne_iff [Finite I] :
    Function.Bijective (P.comparisonOne Q k m ρ hm hs hv A) ↔
      ∀ l, Function.Bijective ((P.single l).comparisonOne (Q.single l) k m ρ hm hs (fun j => hv j.val) A) :=
  bijective_iff_pi _ _ _ _ (P.coord_one Q k m ρ hm hs hv A)
    ((Q.part A).coord_bijective k 1) ((P.part (ρ ⁻¹' A)).coord_bijective k 1)

/-- 定理16.25 の実セル交差の比較と成分射影の可換性。 -/
theorem coord_meet (n : ℤ) (l : I) (x : ((Q.meet A B).complex k).homology n) :
    (P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).coord k n l ((homologyMap (P.meetMap Q k m ρ hm hs hv A B) n).hom x) =
      (homologyMap ((P.single l).meetMap (Q.single l) k m ρ hm hs (fun j => hv j.val) A B) n).hom ((Q.meet A B).coord k n l x) :=
  (P.meet (ρ ⁻¹' A) (ρ ⁻¹' B)).coord_map (Q.meet A B) k m (Prod.map ρ ρ) hm
    (P.mapsSupport_meet Q m ρ hs A B) (fun l => (hv l).prodMap (hv l)) n l x

/-- 定理16.25 の二つの比較正方形を双積に移す。 -/
private theorem sum_square {A B C D E F G H : ModuleCat.{u} k}
    {f : A ⟶ C} {g : B ⟶ D} {p : C ⟶ G} {q : D ⟶ H}
    {f' : E ⟶ G} {g' : F ⟶ H} {p' : A ⟶ E} {q' : B ⟶ F}
    (a : f ≫ p = p' ≫ f') (b : g ≫ q = q' ≫ g') :
    biprod.map f g ≫ biprod.map p q = biprod.map p' q' ≫ biprod.map f' g' := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, biprod.map_fst_assoc, a]
  · simp only [Category.assoc, biprod.map_snd, biprod.map_snd_assoc, b]

/-- 定理16.25 の局所比較の直和は成分射影と可換。 -/
theorem local_select (n : ℤ) (l : I) :
    P.localMap k n Q m ρ hm hs hv A B ≫ P.localSelect k (ρ ⁻¹' A) (ρ ⁻¹' B) n l =
    Q.localSelect k A B n l ≫ (P.single l).localMap k n (Q.single l) m ρ hm hs (fun j => hv j.val) A B :=
  sum_square k (P.part_select Q k m ρ hm hs hv A n l) (P.part_select Q k m ρ hm hs hv B n l)

/-- 定理16.25 の q と零次の余核の射影の可換性。 -/
theorem coord_q (l : I) (x : Q.QSpace k A B) :
    P.qCoord k (ρ ⁻¹' A) (ρ ⁻¹' B) l (P.qMap Q k m ρ hm hs hv A B x) = (P.single l).qMap (Q.single l) k m ρ hm hs (fun j => hv j.val) A B (Q.qCoord k A B l x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z => exact congrArg Submodule.Quotient.mk (P.coord_meet Q k m ρ hm hs hv A B 0 l z)

/-- 定理16.25 の p と一次の核の射影の可換性。 -/
theorem coord_p (l : I) (x : Q.PSpace k A B) :
    P.pCoord k (ρ ⁻¹' A) (ρ ⁻¹' B) l (P.pMap Q k m ρ hm hs hv A B x) = (P.single l).pMap (Q.single l) k m ρ hm hs (fun j => hv j.val) A B (Q.pCoord k A B l x) :=
  Subtype.ext (ConcreteCategory.congr_hom (P.local_select Q k m ρ hm hs hv A B 1 l) x.val)

end Area

end SHIGURE.Diagnostic.Gluing
