import Formal.SHIGURE.Part5.Transport.SetNoAdjoint
import Mathlib.CategoryTheory.Types.Basic

/-!
# 構成14.6b　集合圏への包含との同定

## Implementation notes

記号のない署名の構造射は関数で尽くされる。第1章の存在式を満たすモデルを
非空集合の充満部分圏に移し、忘却関手を両側の圏同値を介して包含と同定する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational.Existence

/-- 唯一の sort を読む関手。 -/
def carrier : Model sets.{u} ⥤ Type u where
  obj A := A.obj.carrier PUnit.unit
  map f := ↾(f.hom.onSort PUnit.unit)

/-- 集合圏への関手は対象の唯一の担体を返す。 -/
theorem carrier_obj (A : Model sets.{u}) :
    carrier.obj A = A.obj.carrier PUnit.unit := rfl

/-- 集合圏への関手は構造射を唯一の成分に送る。 -/
theorem carrier_map {A B : Model sets.{u}} (f : A ⟶ B) (x : A.obj.carrier PUnit.unit) :
    carrier.map f x = f.hom.onSort PUnit.unit x := rfl

/-- 集合圏との同値。 -/
instance carrier_equivalence : carrier.{u}.IsEquivalence where
  faithful := ⟨by
    intro A B f g e
    apply Model.hom_ext
    rintro ⟨⟩ x
    exact congr_fun e x⟩
  full := ⟨fun {A B} f =>
    ⟨⟨mapOfFunction (A := A.obj) (B := B.obj) (fun x => f x)⟩,rfl⟩⟩
  essSurj := ⟨fun X => ⟨ofType X,⟨Iso.refl _⟩⟩⟩

/-- 非空集合の充満部分圏に使う既存の述語。 -/
abbrev nonemptySets : ObjectProperty (Type u) := Nonempty

/-- 充満部分圏は2点集合を含み空集合を含まない。 -/
theorem nonempty_test :
    nonemptySets.{u} (ULift Bool) ∧ ¬ nonemptySets.{u} PEmpty :=
  ⟨⟨ULift.up false⟩, fun h => h.elim fun x => nomatch x⟩

/-- 存在式を満たすモデルの唯一の担体を読む関手。 -/
def underlying : Model inhabited.{u}.theory ⥤ nonemptySets.FullSubcategory :=
  nonemptySets.lift (inhabited.forget ⋙ carrier) (fun A => (holds_iff A.obj).mp A.property)

/-- 非空な担体への関手の対象の計算。 -/
theorem underlying_obj (A : Model inhabited.{u}.theory) :
    (underlying.obj A).obj = A.obj.carrier PUnit.unit := rfl

/-- 非空な担体への関手の射の計算。 -/
theorem underlying_map {A B : Model inhabited.{u}.theory} (f : A ⟶ B)
    (x : A.obj.carrier PUnit.unit) :
    (underlying.map f).hom x = f.hom.onSort PUnit.unit x := rfl

/-- 非空集合の圏との同値。 -/
instance underlying_equivalence : underlying.{u}.IsEquivalence where
  faithful := ⟨by
    intro A B f g e
    apply Model.hom_ext
    rintro ⟨⟩ x
    exact congr_fun (congrArg InducedCategory.Hom.hom e) x⟩
  full := ⟨fun {A B} f =>
    ⟨⟨mapOfFunction (A := A.obj) (B := B.obj) (fun x => f.hom x)⟩,rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨(ofType X.obj).obj,(holds_iff _).mpr X.property⟩,⟨Iso.refl _⟩⟩⟩

/-- 唯一の sort を読むと存在式の忘却が非空集合の包含になる。 -/
theorem square : underlying.{u} ⋙ nonemptySets.ι = inhabited.forget ⋙ carrier := rfl

/-- 構成14.6b。非空集合から集合への包含には左随伴が存在しない。 -/
theorem inclusion_not_isRightAdjoint : ¬ nonemptySets.{u}.ι.IsRightAdjoint := by
  intro h
  have r : (inhabited.{u}.forget ⋙ carrier).IsRightAdjoint := by
    rw [← square]
    infer_instance
  let e : (inhabited.{u}.forget ⋙ carrier) ⋙ carrier.inv ≅ inhabited.forget :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ carrier.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  exact forget_not_isRightAdjoint (Functor.isRightAdjoint_of_iso e)

end SHIGURE.Transport.Equational.Existence
