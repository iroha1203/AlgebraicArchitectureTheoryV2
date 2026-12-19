import Formal.SHIGURE.Part5.Transport.SetExistence
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# 構成14.6b　非空性を忘れる関手に左随伴が存在しない例

## Implementation notes

第1章の `LawExtension.forget` に対して反例を示すため、一つの sort の写像を
構造射にして、空集合からの射と2点集合への定数射をモデル圏の中で比較する。
集合の圏との同値を経由すると、これらの射をモデル圏に移す手順が別に必要になる。
空集合の始対象性は随伴の射集合の同値で移し、始対象の選択には依存しない。
-/

open CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace SHIGURE.Transport.Equational.Existence

/-- 構成14.6b の反例の署名には記号がなく、唯一の sort の任意の写像が構造射を与える。 -/
def mapOfFunction {A B : Structure signature.{u}}
    (f : A.carrier PUnit.unit → B.carrier PUnit.unit) : StructureMap A B where
  onSort s := by cases s; exact f
  total_comm t := nomatch t
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q := nomatch q

/-- `mapOfFunction` の担体上の作用を元の写像で計算する。 -/
theorem mapOfFunction_apply {A B : Structure signature.{u}}
    (f : A.carrier PUnit.unit → B.carrier PUnit.unit) (x : A.carrier PUnit.unit) :
    (mapOfFunction (A := A) (B := B) f).onSort PUnit.unit x = f x := rfl

/-- 構成14.6b の元の理論では、空集合から各モデルへの射は空写像に限られる。 -/
def isInitialEmpty : IsInitial (ofType.{u} PEmpty) :=
  IsInitial.ofUniqueHom
    (fun A => ⟨mapOfFunction (A := (ofType PEmpty).obj) (B := A.obj) PEmpty.elim⟩)
    (fun _ _ => Model.hom_ext fun _ x => nomatch x)

/-- 構成14.6b の任意の非空モデルから `two` の指定した点への定数射。 -/
def constant (A : Model inhabited.{u}.theory) (b : Bool) : A ⟶ two :=
  ⟨mapOfFunction (A := A.obj) (B := two.obj) (fun _ => ULift.up b)⟩

/-- 構成14.6b の存在式から得た元で評価すると、二つの定数射を区別できる。 -/
theorem constant_ne (A : Model inhabited.{u}.theory) : constant A false ≠ constant A true := by
  obtain ⟨x⟩ := (holds_iff A.obj).mp A.property
  intro h
  have e : false = true := congrArg
    (fun f : A ⟶ two => (show ULift.{u} Bool from f.hom.onSort PUnit.unit x).down) h
  cases e

/-- 構成14.6b で存在式を課した任意のモデルは、`two` への射の一意性を満たさない。 -/
theorem not_isInitial (A : Model inhabited.{u}.theory) : ¬ Nonempty (IsInitial A) := by
  rintro ⟨h⟩
  exact constant_ne A (h.hom_ext _ _)

/-- 構成14.6b の反例。左随伴があれば空集合の像が非空モデルの圏の始対象になる。 -/
theorem forget_not_isRightAdjoint : ¬ inhabited.{u}.forget.IsRightAdjoint := by
  rintro ⟨⟨L, ⟨adj⟩⟩⟩
  apply not_isInitial (L.obj (ofType PEmpty))
  refine ⟨IsInitial.ofUniqueHom
    (fun A => (adj.homEquiv (ofType PEmpty) A).symm (isInitialEmpty.to _)) ?_⟩
  intro A f
  apply (adj.homEquiv (ofType PEmpty) A).injective
  exact isInitialEmpty.hom_ext _ _

end SHIGURE.Transport.Equational.Existence
