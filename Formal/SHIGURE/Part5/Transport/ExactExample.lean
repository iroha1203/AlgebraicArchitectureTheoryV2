import Formal.SHIGURE.Part5.Transport.ExactNativeExample
import Formal.SHIGURE.Part5.Transport.ExactReadout

/-!
# 定理14.5　値の反転、重複する報告、非可逆な後続射

## Implementation notes

同じ一つの観測事実に二つの外部入力が対応する。値の反転に沿う標準射で
観測を計算し、非可逆な定値写像についても前合成を検査する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Sample

/-- 観測の入力を真に指定する。 -/
def input : Assignment states [none] := Assignment.cons true .empty

/-- 値の部分構造を底の指定値と照合する。 -/
theorem values_eq : inclusion.val.restrict observed = data := by
  have h : (inclusion.val.restrict observed).partialDomain = data.partialDomain :=
    funext fun p => nomatch p
  refine Structure.ext rfl ?_ ?_ (heq_of_eq h) ?_ ?_
  · apply heq_of_eq
    funext f x
    cases f
    rfl
  · exact heq_of_eq (funext fun r => nomatch r)
  · exact Structure.partialValue_heq h _ _ (fun p => nomatch p)
  · exact heq_of_eq (funext fun q => nomatch q)

/-- 値の同定を各原始写像に適用するための同型。 -/
def frame : (Values.read Unit).obj sample ≅ (Values.prescribed _).obj base :=
  eqToIso (congrArg (Values.mk base.lang) values_eq)

/-- 宣言も値も変えない同定。 -/
theorem frame_fixed : frame.hom.lang = 𝟙 base.lang := by
  let f (v : Structure values) := Values.mk base.lang v
  have h (x y : Structure values) (e : x = y) :
      (eqToIso (congrArg f e)).hom.lang = 𝟙 base.lang := by cases e; rfl
  exact h _ _ values_eq

/-- 値表示を等式で同定したときの元の計算。 -/
theorem frame_value (x y : Structure values) (e : x = y)
    (s : values.SortType) (v : x.carrier s) :
    Values.point (eqToIso (congrArg (Values.mk base.lang) e)).hom ⟨s,v⟩ =
      ⟨s,cast (congrArg (fun a => a.carrier s) e) v⟩ := by
  cases e
  exact Sigma.ext rfl (heq_of_eq (overId_apply (StructureMap.id _) s v))

/-- 真の入力とその観測値を一つの事実として保持した実現。 -/
def reading : Total (fun _ : Unit => ℤ) (native Unit) where
  base := base
  obj := sample
  frame := frame
  same := rfl
  fixed := frame_fixed
  scalar j := ⟨rfl,fun x => (Sigma.mk.inj (frame_value _ _ values_eq false x)).2⟩
  atom := ⟨fun _ => EvaluationAtom.quantity (A := observed) () input true rfl,
    fun i j _ => (@Subsingleton.elim Unit _ i j)⟩
  labelled _ := by
    change declaration frame.hom.lang _ = _
    rw [frame_fixed]
    rfl

/-- 同じ事実を二回報告しても指定事実は同一であり、報告元は単射でない。 -/
theorem duplicate :
    Set.range (reading.reports (fun _ : Bool => ())) = Set.range reading.atom ∧
    ¬ Function.Injective (fun _ : Bool => ()) := by
  refine ⟨reading.reports_range _ (fun _ => ⟨true,rfl⟩), fun h => ?_⟩
  have he : true = false := h rfl
  cases he

/-- 反転による持ち上げは非可逆な後続射に対しても前合成全単射を与える。 -/
theorem constant_after_flip :
    ¬ IsIso (arrow (fun _ => false)) ∧
      Function.Bijective (Ariadne.precompLift (Total.projection _ (native Unit))
        (Native.canonical reading flip).lift.hom (Z := (Native.canonical reading flip).target) (arrow (fun _ => false))) :=
  ⟨not_exact, (Native.canonical reading flip).bijective _ _⟩

/-- 元の観測は真を返す。 -/
theorem observed_true : Native.observe reading () input = ⟨true,true⟩ :=
  frame_value _ _ values_eq true true

/-- 標準再添字づけで同じ入力の外部値が偽になる。 -/
theorem observed_false :
    let t := Native.canonical reading flip
    Native.observe t.target (t.lift.hom.map.lang.names.onQuantity ())
      (Native.mapInputs t.lift.hom.map input
        (congrArg Arity.inputs (t.lift.hom.map.lang.names.quantityArity ()))) =
      (⟨true,false⟩ : Base.Point base) := by
  intro t
  have h := Native.observe_map t.lift.hom () input
  rw [observed_true] at h
  refine h.trans ?_
  exact Sigma.ext rfl (heq_of_eq (overId_apply (recode Bool.not) true true))

end SHIGURE.Transport.Exact.Sample
