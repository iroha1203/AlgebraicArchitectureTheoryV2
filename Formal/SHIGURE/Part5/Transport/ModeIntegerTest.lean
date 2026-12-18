import Formal.SHIGURE.Part5.Transport.ModeInteger
import Formal.SHIGURE.Part5.Transport.ModeObservation

/-!
# 定理14.5　整数値の量の再符号化

## Implementation notes

原始量を整数 1 で評価する。符号を変える完全な対応と全てを零に送る
後続射を同じ実現で検査する。理論を固定しても変更を許す値対象があるので、
許可された射をそのまま残す必要がある。
定理14.5 の因子分解では、零線形写像が入力 1 を 0 に送るため、
終域に入力 0 のグラフを指定する。入力 1 の指定を終域でも使うと、
零写像は指定事実を保たず、前合成の全単射だけでは実際の因子が得られない。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 一つの理論に観測値の変更を付ける。 -/
abbrev index : Index := SingleObj.star _

/-- 観測値を反転する同型。 -/
def sign : index ≅ index where
  hom := (Neg.neg : Function.End ℤ)
  inv := (Neg.neg : Function.End ℤ)
  hom_inv_id := funext neg_neg
  inv_hom_id := funext neg_neg

/-- 観測値を零へ送る射。 -/
def zero : index ⟶ index := (fun _ : ℤ => (0 : ℤ))

/-- 観測の定値化は完全ではない。 -/
theorem not_exact : ¬ IsIso zero := by
  intro h
  have e := congrFun (show ((inv zero : Function.End ℤ) ∘ (zero : Function.End ℤ)) = id from
    IsIso.hom_inv_id zero) (1 : ℤ)
  have e' := congrFun (show ((inv zero : Function.End ℤ) ∘ (zero : Function.End ℤ)) = id from
    IsIso.hom_inv_id zero) (0 : ℤ)
  exact one_ne_zero (e.symm.trans e')

/-- 観測入力を 1 に指定する。 -/
def input : Assignment raw.carrier [()] := Assignment.cons (1 : ℤ) .empty

/-- 実際の量のグラフを指定する。 -/
def reading : row.Object where
  data := {
    base := base
    obj := ⟨index,model⟩
    frame := Iso.refl _
    same := rfl
    fixed := rfl
    scalar := Values.fixes_id _
    atom := ⟨fun _ => EvaluationAtom.quantity (A := raw) () input (raw.quantity () input) rfl,
      fun x y _ => @Subsingleton.elim Unit _ x y⟩
    labelled := fun _ => rfl }
  prescribed := rfl

/-- 構成14.4 の指定入力を零線形写像で送った先の入力。 -/
def zeroInput : Assignment raw.carrier [()] := Assignment.cons (0 : ℤ) .empty

/-- 定理14.5 の終域。元と同じテンソル実現で、入力 0 の量のグラフを読む。 -/
def zeroReading : row.Object where
  data := { reading.data with
    atom := ⟨fun _ => EvaluationAtom.quantity (A := raw) () zeroInput
      (raw.quantity () zeroInput) rfl, fun x y _ => @Subsingleton.elim Unit _ x y⟩
    labelled := fun _ => rfl }
  prescribed := rfl

/-- 構成14.4 の担体写像。量に入力が一つあるので多重線形性から零を保つ。 -/
def zeroModel : model ⟶ model :=
  ObjectProperty.homMk ({
    onSort := fun _ => 0
    preservesTotal := fun t => nomatch t
    preservesQuantity := fun q _ => by
      symm
      exact (integerQuantity.quantity q).map_coord_zero ⟨(),.here⟩ rfl
  } : integerQuantity ⟶ integerQuantity)

/-- 構成14.4 で値の指定を付ける前の、許可射 `zero` 上の実現の射。 -/
private def zeroLift : reading.data.obj ⟶ zeroReading.data.obj := ⟨zero,zeroModel⟩

/-- 構成14.4 の値写像の可換性。任意の整数に対し、実現と底の作用が一致する。 -/
private theorem zero_values :
    row.evaluation.display.values.map zeroLift =
      (Values.prescribed (fun _ : Empty => ℤ)).map (arrow zero) := by
  refine Values.Hom.ext rfl ?_
  intro s x
  refine (Values.restrict_apply (row.evaluation.functor.map zeroLift) s x).trans ?_
  exact (row.state_apply zeroLift s x).trans (heq_of_eq (overId_apply (act zero) s x).symm)

/-- 構成14.4 の指定事実の保存。量のグラフは入力の一致で決まる。 -/
private theorem zero_fact :
    Native.mapFact (row.evaluation.functor.map zeroLift) (reading.data.atom ()) =
      zeroReading.data.atom () := by
  have graph {x y : Assignment raw.carrier [()]} {u v : ℤ}
      {h : raw.quantity () x = u} {k : raw.quantity () y = v} (e : x = y) :
      EvaluationAtom.quantity (A := raw) () x u h =
        EvaluationAtom.quantity (A := raw) () y v k := by
    cases e
    cases h
    cases k
    rfl
  apply graph
  change Native.mapInputs (row.evaluation.functor.map zeroLift) input rfl = zeroInput
  apply Assignment.ext
  intro s i
  cases i with
  | here => exact eq_of_heq (row.state_apply zeroLift () (1 : ℤ))
  | there j => cases j

/-- 定理14.5 で因子分解する射。零線形写像を指定値と指定事実に同時に作用させる。 -/
def zeroMap : reading ⟶ zeroReading where
  arrow := {
    base := arrow zero
    map := zeroLift
    square := (Category.comp_id _).trans (zero_values.trans (Category.id_comp _).symm)
    facts := fun _ => zero_fact }
  square := (Category.comp_id (arrow zero)).trans (Category.id_comp (arrow zero)).symm

/-- 定理14.5 の前合成全単射を、非可逆な後続射と入力 0 の終域に適用する。 -/
theorem test :
    IsIso sign.hom ∧ ¬ IsIso zero ∧
    Function.Bijective (Ariadne.precompLift row.projection
      (row.canonical reading sign).standard.hom (Z := zeroReading) zero) :=
  ⟨inferInstance,not_exact,row.bijective reading sign zeroReading zero⟩

/-- 定理14.5 の具体例。符号反転の標準射を経由して `zeroMap` を与える
非可逆な底射 `zero` 上の因子はただ一つ存在する。 -/
theorem factor :
    let t := row.canonical reading sign
    ∃! k : {k : t.target ⟶ zeroReading // row.projection.map k = zero},
      t.standard.hom ≫ k.val = zeroMap := by
  intro t
  obtain ⟨k,h,u⟩ := (Function.bijective_iff_existsUnique _).mp test.2.2 ⟨zeroMap,rfl⟩
  exact ⟨k,congrArg Subtype.val h,fun f hf => u f (Subtype.ext hf)⟩

end SHIGURE.Transport.Exact.Integer
