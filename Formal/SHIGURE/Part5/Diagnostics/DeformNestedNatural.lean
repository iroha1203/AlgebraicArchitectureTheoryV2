import Formal.SHIGURE.Part5.Diagnostics.DeformNestedLaw

/-!
# 定理16.22　混合列の自然性

## Implementation notes

細分では全射の同じ逆像、基本変形では同じ領域を用いる。往復の合成則を使えば、入力と出力の両方の補正に対して同じ帰納法を使える。
-/

universe u v w r s t j
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {S I : Type s} {V : I → Type t} {D : ReadingData.{s,t,j} S I V}
  {K L : Cells.{u}} {T : Type v}
variable {p q z : Stage.{u,v,s,t,j} D}

/-- 定理16.22 の固定した台集合での有限列。両鎖写像と両端の補正の包含自然性。 -/
theorem Series.coherent {U : Support K T} {W : Support L T} {A B : Set T}
    (d : Series.{u,v,w} U W) (Λ : Type r) [CommRing Λ] (hu : U.FaceMono) (h : A ⊆ B) :
    (d.both Λ hu A).Coherent (d.both Λ hu B) (Chain.inclusion Λ hu h)
      (Chain.inclusion Λ (d.mono hu) h) := by
  induction d with
  | nil => exact Both.Coherent.ident _
  | cons d _ ih => exact (d.coherent Λ hu h).trans (ih (d.mono hu))

/-- 定理16.22 の混合列の包含自然性。各 Law 成分とラベル指定なしの領域をともに扱う。 -/
theorem Nested.coherent {d : Route.{u,v,w,s,t,j} p z} {B : Upper p} {C : Upper z}
    (t : Nested d B C) (Λ : Type r) [CommRing Λ] (a : Option (Label D.value)) :
    (d.both Λ a).Coherent (t.upper.both Λ a) (p.inc Λ B a) (z.inc Λ C a) := by
  induction t with
  | nil => exact Both.Coherent.ident _
  | @move p _ _ _ d _ B _ _ ih => exact (p.move_coherent Λ d B a).trans ih
  | @refine p _ _ q h ρ e _ B _ _ ih => exact (p.finer_coherent Λ q h ρ e B a).trans ih
  | @back p _ _ q h ρ e _ B _ _ ih => exact (p.finer_coherent Λ q h ρ e B a).symm.trans ih

end SHIGURE.Diagnostic.Deformation
