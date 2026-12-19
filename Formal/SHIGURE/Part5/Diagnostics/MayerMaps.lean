import Formal.SHIGURE.Part5.Diagnostics.MayerSum
import Formal.SHIGURE.Part5.Diagnostics.MayerLong

/-!
# 定理16.24　二領域のコホモロジーの直和と誘導射

## Implementation notes

直和への制限と差制限を実際のコホモロジー直和の上で述べるため、複体の直和のコホモロジーを homologySum で移す。連結射の両端にはこの移動を入れない。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CategoryTheory.Limits HomologicalComplex CochainComplex
namespace Area
variable (P : Area K T I) (Λ : Type r) [CommRing Λ] (A B : Set T) (n : ℤ)

/-- 式(16.24b) の二つの局所項をまとめる同型。 -/
abbrev localIso := homologySum ((P.part A).complex Λ) ((P.part B).complex Λ) n

/-- 式(16.24b) で和集合から両領域に制限する誘導射。 -/
def toLocal := homologyMap (P.row Λ A B).f n ≫ (P.localIso Λ A B n).hom

/-- 式(16.24b) の差制限の誘導射。 -/
def toMeet := (P.localIso Λ A B n).inv ≫ homologyMap (P.row Λ A B).g n

/-- 式(16.24b) の制限を、誘導射の後で直和同型を取る形に戻す。 -/
theorem toLocal_eq_homologyMap_comp :
    P.toLocal Λ A B n = homologyMap (P.row Λ A B).f n ≫ (P.localIso Λ A B n).hom := rfl

/-- 式(16.24b) の差制限を、直和同型の逆の後で誘導射を取る形に戻す。 -/
theorem toMeet_eq_comp_homologyMap :
    P.toMeet Λ A B n = (P.localIso Λ A B n).inv ≫ homologyMap (P.row Λ A B).g n := rfl

/-- 式(16.24b) の連結射。 -/
abbrev delta := connecting (P.short Λ A B) n

/-- 式(16.24b) の制限は両領域への制限の誘導射を組にしたもの。 -/
theorem toLocal_eq :
    P.toLocal Λ A B n = biprod.lift
      (homologyMap (P.res Λ (show A ⊆ A ∪ B from Set.subset_union_left)) n)
      (homologyMap (P.res Λ (show B ⊆ A ∪ B from Set.subset_union_right)) n) := by
  unfold toLocal localIso
  rw [row_f]
  apply biprod.hom_ext
  · rw [Category.assoc, homologySum_hom_fst, ← homologyMap_comp, biprod.lift_fst, biprod.lift_fst]
  · rw [Category.assoc, homologySum_hom_snd, ← homologyMap_comp, biprod.lift_snd, biprod.lift_snd]

/-- 式(16.24b) の差は第一制限の誘導射から第二制限の誘導射を引く。 -/
theorem toMeet_eq :
    P.toMeet Λ A B n = biprod.desc (homologyMap (P.fstRes Λ A B) n)
      (-homologyMap (P.sndRes Λ A B) n) := by
  unfold toMeet localIso
  rw [row_g]
  apply biprod.hom_ext'
  · rw [← Category.assoc, inl_homologySum_inv, ← homologyMap_comp, biprod.inl_desc, biprod.inl_desc]
  · rw [← Category.assoc, inr_homologySum_inv, ← homologyMap_comp, biprod.inr_desc, biprod.inr_desc]
    exact (homologyFunctor (ModuleCat.{max i u r} Λ) (ComplexShape.up ℤ) n).map_neg (f := P.sndRes Λ A B)

end Area

end SHIGURE.Diagnostic.Gluing
