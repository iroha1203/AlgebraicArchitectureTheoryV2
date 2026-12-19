import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBoundedPullback

/-!
# 構成14.10b　全テストにおける多項式操作の圏

## Implementation notes

第7章の有限局所自由加群と独立の自然な操作を用いる。
操作の次数は担体の射に含めず、宣言した原始操作について別に検査する。
状態写像に用いる線形写像は ofModuleHom でこの圏の射になる。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}

/-- 有限局所自由な担体。全テストでの操作を射とするため加群圏の対象を包む。 -/
structure Carrier (X : Scheme.{u}) where
  /-- 実際の加群層。 -/
  obj : X.Modules
  /-- 有限局所自由性。 -/
  finite : IsFiniteLocallyFreeModule obj

namespace Carrier
variable {A B : Carrier X}

/-- テスト全体で自然な写像を合成する。 -/
instance category : Category (Carrier X) where
  Hom A B := SheafNaturalMap A.obj B.obj
  id A := SheafNaturalMap.identity A.obj
  comp f g := f.comp g
  id_comp _ := SheafNaturalMap.ext (fun _ _ _ => rfl)
  comp_id _ := SheafNaturalMap.ext (fun _ _ _ => rfl)
  assoc _ _ _ := SheafNaturalMap.ext (fun _ _ _ => rfl)

/-- 各相対テスト上で元と操作を読む。 -/
def points {T : Scheme.{u}} (q : T ⟶ X) : Carrier X ⥤ Type u where
  obj A := ModulePoint A.obj q
  map f := f.app T q

/-- 全テストでの点ごとの比較による射の外延性。 -/
@[ext] theorem hom_ext {f g : A ⟶ B}
    (h : ∀ (T : Scheme.{u}) (q : T ⟶ X) (x : ModulePoint A.obj q),
      (points q).map f x = (points q).map g x) : f = g :=
  SheafNaturalMap.ext h

/-- 第7章の自然な操作の係数変更。 -/
def pull (f : Y ⟶ X) : Carrier X ⥤ Carrier Y where
  obj A := ⟨(Scheme.Modules.pullback f).obj A.obj,A.finite.pullback⟩
  map h := SheafNaturalMap.pullback f h
  map_id A := SheafNaturalMap.identity_pullback f A.obj
  map_comp h k := SheafNaturalMap.comp_pullback f h k

/-- 指定した次数以下の操作は係数変更しても指定次数以下。 -/
theorem bounded (f : Y ⟶ X) (d : ℕ) {p : A ⟶ B} (h : HasSheafDegreeLE A.obj B.obj d p) :
    HasSheafDegreeLE ((pull f).obj A).obj ((pull f).obj B).obj d ((pull f).map p) :=
  HasSheafDegreeLE.pullback f A.finite B.finite d h

/-- 線形な状態写像を全テスト上で読む。 -/
def linear (h : A.obj ⟶ B.obj) : A ⟶ B := SheafNaturalMap.ofModuleHom h

/-- 線形写像の係数変更を同じ自然な操作に送る。 -/
theorem linear_pull (f : Y ⟶ X) (h : A.obj ⟶ B.obj) :
    (pull f).map (linear (A := A) (B := B) h) =
      linear (A := (pull f).obj A) (B := (pull f).obj B) ((Scheme.Modules.pullback f).map h) :=
  SheafNaturalMap.ofModuleHom_pullback _ _

end Carrier

end SHIGURE.Transport.Execution.Marked.Poly
