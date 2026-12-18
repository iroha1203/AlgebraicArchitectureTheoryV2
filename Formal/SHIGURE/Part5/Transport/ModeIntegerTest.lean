import Formal.SHIGURE.Part5.Transport.ModeInteger
import Formal.SHIGURE.Part5.Transport.ModeObservation

/-!
# 定理14.5　整数値の量の再符号化

## Implementation notes

原始量を整数 1 で評価する。符号を変える完全な対応と全てを零に送る
後続射を同じ実現で検査する。理論を固定しても変更を許す値対象があるので、
許可された射をそのまま残す必要がある。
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

/-- 許可理論上の任意の後続射に対する全単射を、非可逆な射に適用する。 -/
theorem test :
    IsIso sign.hom ∧ ¬ IsIso zero ∧
    Function.Bijective (Ariadne.precompLift row.projection
      (row.canonical reading sign).standard.hom (Z := reading) zero) :=
  ⟨inferInstance,not_exact,row.bijective reading sign reading zero⟩

end SHIGURE.Transport.Exact.Integer
