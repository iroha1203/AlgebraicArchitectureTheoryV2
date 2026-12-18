import Formal.SHIGURE.Part5.Transport.ExactExample

/-!
# 定理14.5　非可逆な後続射に沿う実際の因子分解

## Implementation notes

二値観測の状態と値をともに真へ送る。最後に値を反転すると、
定値の偽へ移る。標準射の後ろから出る射の存在と一意性を、
具体的な合成を指定して前合成の全単射から取り出す。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Sample

/-- 状態と観測値を同時に真へ送り、係数は動かさない。 -/
def collapseState : StructureMap observed observed where
  onSort
    | none => fun _ => true
    | some s => (recode (fun _ => true)).onSort s
  total_comm _ _ := rfl
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm _ _ := rfl

/-- 観測の指定を付ける前の構造保存射。 -/
def collapse : sample ⟶ sample := ⟨Vocabulary.identity _, overId collapseState⟩

/-- 定値写像は表示の両側で同じ値を与える。 -/
theorem collapse_square :
    (Values.read Unit).map collapse ≫ frame.hom =
      frame.hom ≫ (Values.prescribed _).map (arrow (fun _ => true)) := by
  refine Values.Hom.ext ?_ ?_
  · change 𝟙 base.lang ≫ frame.hom.lang = frame.hom.lang ≫ 𝟙 base.lang
    rw [Category.id_comp, Category.comp_id]
  intro s x
  suffices h : Values.point ((Values.read Unit).map collapse ≫ frame.hom) ⟨s,x⟩ =
      Values.point (frame.hom ≫ (Values.prescribed _).map (arrow (fun _ => true))) ⟨s,x⟩ from
    (Sigma.mk.inj h).2
  rw [Values.point_comp, Values.point_comp]
  have hr : Values.point ((Values.read Unit).map collapse) ⟨s,x⟩ =
      ⟨s,(recode (fun _ => true)).onSort s x⟩ := by
    refine Sigma.ext rfl ((Values.restrict_apply collapse s x).trans ?_)
    exact heq_of_eq (overId_apply collapseState (some s) x)
  rw [hr]
  have hv (v : carrier s) : Values.point frame.hom ⟨s,v⟩ = ⟨s,v⟩ :=
    frame_value _ _ values_eq s v
  rw [hv,hv]
  exact Sigma.ext rfl (heq_of_eq (overId_apply (recode (fun _ => true)) s x).symm)

/-- 元の指定入力が真なので、指定した観測事実を保つ。 -/
def constantMap : reading ⟶ reading where
  map := collapse
  base := arrow (fun _ => true)
  square := collapse_square
  facts _ := by
    have graph {x y : Assignment states [none]} {u v : Bool}
        {h : observed.quantity () x = u} {k : observed.quantity () y = v} (e : x = y) :
        EvaluationAtom.quantity (A := observed) () x u h =
          EvaluationAtom.quantity (A := observed) () y v k := by
      cases e
      cases h
      cases k
      rfl
    apply graph
    change Native.mapInputs collapse input rfl = input
    apply Assignment.ext
    intro s i
    cases i with
    | here => exact overId_apply collapseState none true
    | there j => cases j

/-- 反転の前後で定値写像の出力だけが変わる。 -/
theorem constant_base :
    arrow (fun _ => true) ≫ flip.hom = flip.hom ≫ arrow (fun _ => false) := by
  refine Base.Hom.ext rfl ?_
  intro s x
  rw [Base.comp_apply, Base.comp_apply]
  change HEq ((overId (recode Bool.not)).onSort s
    ((overId (recode (fun _ => true))).onSort s x))
    ((overId (recode (fun _ => false))).onSort s ((overId (recode Bool.not)).onSort s x))
  simp only [overId_apply]
  cases s <;> rfl

/-- 後続の底射が非可逆なときの、指定された射の一意的因子分解。 -/
theorem factor :
    let L := (Native.canonical reading flip).lift
    ∃! k : {k : (Native.canonical reading flip).target ⟶ (Native.canonical reading flip).target //
        k.base = arrow (fun _ => false)}, L.hom ≫ k.val = constantMap ≫ L.hom := by
  intro L
  obtain ⟨k,h,u⟩ := (Function.bijective_iff_existsUnique _).mp constant_after_flip.2
    ⟨constantMap ≫ L.hom,constant_base⟩
  exact ⟨k,congrArg Subtype.val h,fun f hf => u f (Subtype.ext hf)⟩

end SHIGURE.Transport.Exact.Sample
