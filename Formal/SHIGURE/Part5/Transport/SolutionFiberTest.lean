import Formal.SHIGURE.Part5.Transport.SolutionFiberEquivalence

/-!
# 定理14.10　評価の同一視と解の区別

## Implementation notes

第8章の端点ファイバーに二つの記録を置く。記録を保持したまま
評価だけを単元集合へ送る。評価条件を一点に狭めた場合も同じ写像で検査する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
noncomputable section
namespace SHIGURE.Transport.Solution.Sample

/-- 固定する端点。 -/
def point : Discrete Unit := .mk ()

/-- 両記録が同じ端点をもつ。 -/
def projection : Discrete Bool ⥤ Discrete Unit := (Functor.const _).obj point

/-- 固定同定付き記録で読み取るビット。 -/
def bit : Formula (EndpointFiber projection point) Bool :=
  .leaf (Limits.CategoricalPullback.π₁ _ _)

/-- 同じ記録での単元値。 -/
def star : Formula (EndpointFiber projection point) Unit :=
  .leaf ((Functor.const _).obj point)

/-- 比較には恒等を用い、観測値のみを忘れる。 -/
theorem collapse : Formula.Respects
    (endpointFiberMap (F' := projection) (𝟭 _) (𝟭 _) (Iso.refl projection)
      point point (Iso.refl _)) bit star (fun _ => ()) :=
  .leaf fun _ => rfl

/-- 各ビットに対応する構成8.8 の解。 -/
def solution (b : Bool) : Fiber bit Set.univ :=
  conditionalFiberObj projection point bit.evaluation Set.univ (.mk b) (Iso.refl _)
    ⟨b,Set.mem_univ _⟩ rfl

/-- 記録・固定同定・値を保つ解族関手への適用。 -/
def forget : Fiber bit Set.univ ⥤ Fiber star Set.univ :=
  transport collapse (fun {_} _ => Set.mem_univ _)

/-- 出力が等しくても比較射が新しく生じることはない。 -/
theorem distinct :
    (forget.obj (solution false)).snd = (forget.obj (solution true)).snd ∧
    ¬ Nonempty (forget.obj (solution false) ⟶ forget.obj (solution true)) :=
  ⟨rfl,fun ⟨f⟩ => Bool.false_ne_true (Discrete.eq_of_hom f.fst.fst)⟩

/-- 一つのビットだけを許容すると保存するが反映しない。 -/
theorem fails_reflection :
    Set.MapsTo (fun _ => ()) ({true} : Set Bool) Set.univ ∧
    ¬ (∀ x, star.eval x ∈ Set.univ → bit.eval x ∈ ({true} : Set Bool)) :=
  ⟨fun {_} _ => Set.mem_univ _,fun h => Bool.false_ne_true
    (h (solution false).fst (Set.mem_univ _))⟩

/-- 非単射な評価写像を使った上記の関手は圏同値である。 -/
theorem forget_equivalence : forget.IsEquivalence :=
  transport_equivalence collapse (V := Set.univ) (V' := Set.univ)
    (fun {_} _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)

/-- 真だけを残す評価条件で同じ写像を使う。 -/
def narrow : Fiber bit {true} ⥤ Fiber star Set.univ :=
  transport collapse fails_reflection.1

/-- 反映を外すと偽の記録を同型を許しても復元できない。 -/
theorem narrow_not_essSurj : ¬ narrow.EssSurj := by
  intro he
  obtain ⟨x,⟨e⟩⟩ := he.mem_essImage (forget.obj (solution false))
  have h : x.fst.fst.as = x.snd.as.val := Discrete.eq_of_hom x.iso.hom
  have k : x.fst.fst.as = false := Discrete.eq_of_hom e.hom.fst.fst
  exact Bool.false_ne_true (k.symm.trans (h.trans x.snd.as.property))

end SHIGURE.Transport.Solution.Sample
