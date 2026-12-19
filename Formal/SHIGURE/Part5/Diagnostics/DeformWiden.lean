import Formal.SHIGURE.Part5.Diagnostics.DeformNestedNatural

/-!
# 定理16.22　任意の混合列と全領域での比較

## Implementation notes

全領域はどの写像でも逆像が全領域となる。これを使って、逆細分まで含む任意の混合列が全体との可換性を持つことを、領域の対応の入力なしに示す。
-/

universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

namespace Route

/-- 定理16.22 の全領域との比較は任意の列について存在する。 -/
def full (d : Route.{u,v,w,s,t,j} p z) :
    Nested d ⟨Set.univ,Set.subset_univ _⟩ ⟨Set.univ,Set.subset_univ _⟩ := by
  induction d with
  | nil => exact .nil _
  | move d _ ih => exact .move d ih
  | @refine p z F q h ρ e _ ih =>
    exact .refine (p := p) (B := ⟨Set.univ,Set.subset_univ _⟩) q h ρ e ih
  | @back p z F q h ρ e _ ih =>
    exact .back (p := p) (B := ⟨Set.univ,Set.subset_univ _⟩) q h ρ e ih

/-- 定理16.22 の列の全領域への包含は両鎖写像と両端の往復ホモトピーを保つ。 -/
theorem full_coherent (d : Route.{u,v,w,s,t,j} p z)
    (Λ : Type r) [CommRing Λ] (a : Option (Label D.value)) :
    (d.both Λ a).Coherent (d.full.upper.both Λ a)
      (p.inc Λ ⟨Set.univ,Set.subset_univ _⟩ a) (z.inc Λ ⟨Set.univ,Set.subset_univ _⟩ a) :=
  d.full.coherent Λ a

end Route

end SHIGURE.Diagnostic.Deformation
