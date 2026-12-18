import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics

/-!
# 補題14.6a　全域多重線形構造とスカラー制限

## Implementation notes

第7章の全域テンソル表示で各担体を可変加群として扱う。
量の欄も可変出力の多重線形操作として使える。固定値への同定は持たせない。
Law の単一出力条件は表示の各等式の終域で検査する。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {k : Type u} [CommRing k]

/-- 全ての等式が一つの可変担体に出力するという条件。 -/
def SingleOutput (P : SemanticChanges.TensorTheory.Presentation k) : Prop :=
  ∀ l, ∃ s, (P.law l).target = TensorShape.sort s

variable (R : Type u) {S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {σ : Signature.{u}}

/-- 担体は変えず、元の S 作用を環射に沿って制限する。 -/
abbrev carrier (M : ModuleCat.{u} S) := (ModuleCat.restrictScalars (algebraMap R S)).obj M

/-- 制限した加群と元の加群の間のスカラー作用の整合。 -/
theorem tower (M : ModuleCat.{u} S) :
    letI : Module R M := (carrier R M).isModule
    IsScalarTower R S M :=
  by
    letI : Module R M := (carrier R M).isModule
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- 元の多重線形写像を R 上の写像として読む。零入力の値も同じである。 -/
def operation {K : Type u} (M : K → ModuleCat.{u} S) {a : Arity K}
    (f : TensorOperation S M a) : TensorOperation R (fun s => carrier R (M s)) a := by
  letI (s : K) : Module R (M s) := (carrier R (M s)).isModule
  letI (s : K) : IsScalarTower R S (M s) := tower R (M s)
  exact f.restrictScalars R

/-- 理論の等式を課す前の多重線形構造の制限。 -/
def restrict (B : TensorStructure S σ) : TensorStructure R σ where
  carrier s := carrier R (B.carrier s)
  total f := operation R B.carrier (B.total f)
  quantity q := operation R B.carrier (B.quantity q)

/-- 元の構造保存線形写像は同じ入力に作用する。 -/
def restrictMap {B C : TensorStructure S σ} (g : B ⟶ C) :
    restrict R B ⟶ restrict R C where
  onSort s := ((ModuleCat.restrictScalars (algebraMap R S)).map
    (ModuleCat.ofHom (g.onSort s))).hom
  preservesTotal := g.preservesTotal
  preservesQuantity := g.preservesQuantity

/-- 制限は恒等射と合成をそのまま保つ。 -/
def forgetScalars (σ : Signature.{u}) : TensorStructure S σ ⥤ TensorStructure R σ where
  obj := restrict R
  map := restrictMap R
  map_id _ := rfl
  map_comp _ _ := rfl

end SHIGURE.Transport.Multilinear
