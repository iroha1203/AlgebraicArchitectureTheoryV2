import Formal.SHIGURE.Part3.SemanticChanges.CopyingLedgerModelExamples
import Mathlib.Algebra.Polynomial.Coeff

/-!
# 例16.11　分割台帳の意味同型と操作の係数

## Implementation notes

第7章の台帳のうち apply だけを持つ語彙を使う。例7.3 の分割台帳は二成分の和を
公開し compact を持つので、ここでは例16.11 の操作と第一射影から第1部のモデルを作る。
状態・外部入力・公開値の三つの sort を分け、意味同型では後二者を固定する。
第16章の係数環は任意の可換環で、幾何点への評価では宇宙も変えられる。
第1部のモデル圏で射を合成するときは同じ宇宙で扱い、パラメータの像の等式を
指定して、零パラメータの族にも同じ係数変更を使う。

構成16.8 の名前付き成分は、apply の外部入力に形式変数を入れて展開する。
有限環の元での値から一般の多項式の係数を決めることはできないため、基底環が
すでに k[X] の場合も、外部入力にはその上の新しい不定元を使う。
-/

open CategoryTheory Polynomial
open SHIGURE.SemanticChanges.CopyingProjectionExamples
open SHIGURE.SemanticChanges.CopyingLedgerExamples

noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Jump

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-- 例16.11 の可換環上の操作。外部入力 a による二成分の変化を指定する。 -/
def ledgerApply (t a : R) (x : R × R) : R × R := (x.1 + a, x.2 + t * a)

/-- 例16.11 の公開量 q。状態の第一成分を観測する。 -/
def ledgerRead (x : R × R) : R := x.1

/-- 例16.11 の分割台帳。第7章の外部入力を持つ apply の語彙で実現する。 -/
def ledger (t : R) : Model (theory TargetOperation.{u}) :=
  model (fun _ x a => ledgerApply t a x) ledgerRead

/-- 例16.11 のモデルの原始操作を任意の状態と入力で計算する API。 -/
theorem ledger_total (t a : R) (x : R × R) :
    (ledger t).obj.total PUnit.unit
      (Assignment.cons x (Assignment.cons a Assignment.empty)) = ledgerApply t a x := rfl

/-- 例16.11 のモデルの原始量を任意の状態で計算する API。 -/
theorem ledger_quantity (t : R) (x : R × R) :
    (ledger t).obj.quantity PUnit.unit (Assignment.cons x Assignment.empty) = ledgerRead x := rfl

/-- 例16.11 の h と逆写像。可換環の加減算により互いに逆となる。 -/
def shear (t : R) : R × R ≃ R × R where
  toFun x := (x.1, x.2 + t * x.1)
  invFun x := (x.1, x.2 - t * x.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

/-- 例16.11 の公開量保存。係数 t は任意。 -/
theorem ledgerRead_shear (t : R) (x : R × R) : ledgerRead (shear t x) = ledgerRead x := rfl

/-- 例16.11 の操作の可換性。零パラメータでの入金を t の操作に移す。 -/
theorem shear_ledgerApply (t a : R) (x : R × R) :
    shear t (ledgerApply 0 a x) = ledgerApply t a (shear t x) := by
  refine Prod.ext rfl ?_
  change x.2 + 0 * a + t * (x.1 + a) = x.2 + t * x.1 + t * a
  rw [zero_mul, add_zero, mul_add, add_assoc]

/-- 例16.11 の逆操作の可換性。順方向と状態の同値から従う。 -/
theorem shear_symm_ledgerApply (t a : R) (x : R × R) :
    (shear t).symm (ledgerApply t a x) = ledgerApply 0 a ((shear t).symm x) := by
  apply (shear t).injective
  rw [Equiv.apply_symm_apply, shear_ledgerApply, Equiv.apply_symm_apply]

/-- 例16.11 の意味同型。原始操作と公開量を両方向で保ち、全 sort で逆になる。 -/
def ledgerIso (t : R) : ledger (0 : R) ≅ ledger t where
  hom := nativeModelMap _ _ _ _ (shear t) (fun _ x a => shear_ledgerApply t a x)
    (ledgerRead_shear t)
  inv := nativeModelMap _ _ _ _ (shear t).symm
    (fun _ x a => shear_symm_ledgerApply t a x) (fun _ => rfl)
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply StructureMap.ext
    intro s x
    cases s with
    | state => exact (shear t).symm_apply_apply x
    | parameter | value => rfl
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply StructureMap.ext
    intro s x
    cases s with
    | state => exact (shear t).apply_symm_apply x
    | parameter | value => rfl

/-- 例16.11 の意味同型が状態に作用する式。任意の t に対する射影補題。 -/
theorem ledgerIso_hom_state (t : R) (x : R × R) :
    (ledgerIso t).hom.hom.onSort .state x = (x.1, x.2 + t * x.1) := rfl

/-- 例16.11 の逆同型が状態に作用する式。任意の t に対する射影補題。 -/
theorem ledgerIso_inv_state (t : R) (x : R × R) :
    (ledgerIso t).inv.hom.onSort .state x = (x.1, x.2 - t * x.1) := rfl

/-- 例16.11 の同型は外部入力と公開値を固定する。各 sort の全要素での式。 -/
theorem ledgerIso_fixed (t a : R) :
    (ledgerIso t).hom.hom.onSort .parameter a = a ∧
    (ledgerIso t).hom.hom.onSort .value a = a := ⟨rfl, rfl⟩

/-- 例16.11 の公開量の係数変更。環射に沿って第一成分を移す。 -/
theorem ledgerRead_map (b : R →+* S) (x : R × R) :
    b (ledgerRead x) = ledgerRead (Prod.map b b x) := rfl

/-- 例16.11 の操作の係数変更。任意の環射が状態と外部入力に作用する。 -/
theorem ledgerApply_map (b : R →+* S) (t a : R) (x : R × R) :
    Prod.map b b (ledgerApply t a x) = ledgerApply (b t) (b a) (Prod.map b b x) := by
  exact Prod.ext (map_add b _ _) ((map_add b _ _).trans (congrArg (b x.2 + ·) (map_mul b t a)))

/-- 例16.11 の同型とその逆の自然性。幾何点への評価を含む任意の環射で成り立つ。 -/
theorem shear_map (b : R →+* S) (t : R) (x : R × R) :
    Prod.map b b (shear t x) = shear (b t) (Prod.map b b x) ∧
    Prod.map b b ((shear t).symm x) = (shear (b t)).symm (Prod.map b b x) := by
  constructor
  · exact Prod.ext rfl ((map_add b _ _).trans (congrArg (b x.2 + ·) (map_mul b t x.1)))
  · exact Prod.ext rfl ((map_sub b _ _).trans (congrArg (b x.2 - ·) (map_mul b t x.1)))

variable {T : Type u} [CommRing T]

/-- 例16.11 の係数変更を第1部のモデル射にする。パラメータの像を指定する等式は
一般の点では反射律、零の点では環射の零保存から得られる。 -/
def ledgerChange (b : R →+* T) {t : R} {s : T} (e : b t = s) : ledger t ⟶ ledger s :=
  ObjectProperty.homMk {
    onSort := fun
      | .state => Prod.map b b
      | .parameter => b
      | .value => b
    total_comm := by
      intro _ xs
      subst s
      exact ledgerApply_map b t xs.tail.head xs.head
    relation_mem r := nomatch r
    partial_mem p := nomatch p
    partial_comm p := nomatch p
    quantity_comm _ xs := ledgerRead_map b xs.head }

/-- 例16.11 の係数変更の射影補題。指定した像を持つ環射で三つの sort を移す。 -/
theorem ledgerChange_apply (b : R →+* T) {t : R} {s : T} (e : b t = s)
    (x : R × R) (a : R) :
    (ledgerChange b e).hom.onSort .state x = Prod.map b b x ∧
    (ledgerChange b e).hom.onSort .parameter a = b a ∧
    (ledgerChange b e).hom.onSort .value a = b a := ⟨rfl, rfl, rfl⟩

/-- 例16.11 の意味同型の自然性。係数環射による t の像を s とすると全 sort の合成が一致する。 -/
theorem ledgerIso_naturality (b : R →+* T) {t : R} {s : T} (e : b t = s) :
    (ledgerIso t).hom ≫ ledgerChange b e =
      ledgerChange b (map_zero b) ≫ (ledgerIso s).hom := by
  subst s
  apply ObjectProperty.hom_ext
  apply StructureMap.ext
  intro s x
  cases s with
  | state => exact (shear_map b t x).1
  | parameter | value => rfl

/-- 例16.11 の診断に使う正則読み出し。原点での apply の第二成分の一次係数。 -/
def ledgerCoeff (t : R) : R := (ledgerApply (C t) X (0,0)).2.coeff 1

/-- 例16.11 の読み出しの計算。可換環の元 t を操作から復元する。 -/
theorem ledgerCoeff_eq (t : R) : ledgerCoeff t = t := by
  change coeff (0 + C t * X) 1 = t
  rw [zero_add, coeff_C_mul_X, if_pos rfl]

/-- 例16.11 の読み出しは初期状態によらず、モデル上の原始操作の同じ係数を返す。 -/
theorem ledgerCoeff_total (t : R) (x : R × R) :
    coeff (Prod.snd ((ledger (C t)).obj.total PUnit.unit
      (Assignment.cons (C x.1, C x.2) (Assignment.cons X Assignment.empty)))) 1 =
        ledgerCoeff t := by
  rw [ledger_total, ledgerCoeff_eq]
  change coeff (C x.2 + C t * X) 1 = t
  simp only [coeff_add, coeff_C, one_ne_zero, ↓reduceIte, coeff_C_mul_X, zero_add]

/-- 例16.11 の名前付き係数は任意の係数環射で移る。 -/
theorem ledgerCoeff_map (b : R →+* S) (t : R) :
    b (ledgerCoeff t) = ledgerCoeff (b t) := by rw [ledgerCoeff_eq, ledgerCoeff_eq]

/-- 例16.11 の基底 Spec k[X] で得た係数を任意の点で評価する。 -/
theorem ledgerCoeff_eval {k : Type u} [CommRing k] (b : k[X] →+* S) :
    b (ledgerCoeff X) = b X := by rw [ledgerCoeff_map, ledgerCoeff_eq]

/-- 例16.11 の多項式環上の同型を点 b で評価すると、操作から読み出した係数を
パラメータとする台帳の同型を得る。像の同定は ledgerCoeff_eval で与える。 -/
theorem ledgerIso_eval {k : Type u} [CommRing k] (b : k[X] →+* T) :
    (ledgerIso X).hom ≫ ledgerChange b (ledgerCoeff_eval b).symm =
      ledgerChange b (map_zero b) ≫ (ledgerIso (b (ledgerCoeff X))).hom :=
  ledgerIso_naturality b (ledgerCoeff_eval b).symm

/-- 例16.11 の非零点での反例。公開量を保つ同型の両端で操作係数が異なる。 -/
theorem ledgerCoeff_ne_zero_parameter {t : R} (ht : t ≠ 0) :
    ledgerCoeff t ≠ ledgerCoeff (0 : R) := by
  rw [ledgerCoeff_eq, ledgerCoeff_eq]
  exact ht

end SHIGURE.Diagnostic.Jump
