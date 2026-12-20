import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Endpoint
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Types.Basic

/-!
# 系20.16　観測が適合性を判定できる場合とできない場合

## Implementation notes

同じ二点集合と恒等比較に対し、観測関手だけを変える。全てを一点に送ると
終点の入れ替えを観測できず、単位対との区別が失われる。
-/

namespace SHIGURE.LawSupport.Endpoint

open CategoryTheory Transport.Endpoint

/-- 系20.16 の肯定例。恒等観測の下で端点対から恒等比較の適合性を判定できる。 -/
theorem identity_sufficient :
    Query.Sufficient (project (𝟭 (Type)) Bool Bool)
      (fun g => g.1.hom ≫ 𝟙 Bool = 𝟙 Bool ≫ g.2.hom) :=
  (sufficient_iff (𝟭 (Type)) (.refl Bool)).mpr fun _ _ h => h

/-- 系20.16 の否定例に用いる一点への観測関手。 -/
def forget : Type ⥤ Type := (Functor.const (Type)).obj Unit

/-- 系20.16 の終点の非自明な入れ替え。 -/
def exchange : invisible forget Bool :=
  ⟨(⟨not, not, by decide, by decide⟩ : Bool ≃ Bool).toIso, rfl⟩

/-- 終点だけを交換すると非自明な変更となる。 -/
theorem exchange_ne : exchange ≠ 1 := by
  intro h
  exact (by decide : true ≠ false) (congrArg (fun a : invisible forget Bool => a.val.hom false) h)

/-- 系20.16 の否定例。一点への観測では終点だけを交換した対と単位対を区別できない。 -/
theorem forget_insufficient :
    ¬ Query.Sufficient (project forget Bool Bool)
      (fun g => g.1.hom ≫ 𝟙 Bool = 𝟙 Bool ≫ g.2.hom) := by
  obtain ⟨e, h, hn⟩ := hidden forget (.refl Bool) exchange exchange_ne
  exact fun hs => hn ((hs e).mpr h)

end SHIGURE.LawSupport.Endpoint
