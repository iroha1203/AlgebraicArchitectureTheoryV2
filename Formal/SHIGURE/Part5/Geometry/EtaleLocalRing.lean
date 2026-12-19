import Formal.SHIGURE.Part5.Geometry.EtaleGerm
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Colimits

/-!
# 補題D.1　幾何点における局所環の余極限

## Implementation notes

すべての étale 近傍の大域切断を使い、アフィン開への細分を許す。近傍の圏の宇宙に合わせて各環を ULift し、構造射の引き戻しは元の環で記述する。剰余体そのものを代数閉体と同定すると非完全体を扱えないため、幾何点の体への準同型を取る。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

open CommRingCat

/-- 補題D.1 の近傍の大域関数環。アフィン近傍では座標環を取ることに対応する。 -/
abbrev functions (U : B.Etale) := Γ((overBase U).left, ⊤)

/-- 補題D.1 の近傍の射に沿った関数の引き戻し。 -/
def res {U V : B.Etale} (f : U ⟶ V) : functions V →+* functions U :=
  ((Scheme.Etale.forget B).map f).left.appTop.hom

/-- 補題D.1 の近傍の関数をその上の幾何点で評価する。 -/
def evaluate {U : B.Etale} (y : (lifts x).obj U) : functions U →+* Ω :=
  ((arrow x y).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom

/-- 補題D.1 の評価の細分に関する自然性。 -/
theorem evaluate_res {U V : B.Etale} (f : U ⟶ V) (y : (lifts x).obj U) :
    (evaluate x y).comp (res f) = evaluate x ((lifts x).map f y) := by
  rw [evaluate, evaluate, arrow_map, Scheme.Hom.comp_appTop, Category.assoc]
  rfl

/-- 補題D.1 の大域切断の前層。余極限と同じ宇宙で各切断を使えるようにする。 -/
def rings (B : Scheme.{u}) : B.Etaleᵒᵖ ⥤ CommRingCat.{u+1} where
  obj U := .of (ULift.{u+1} (functions U.unop))
  map f := ofHom (ULift.ringEquiv.symm.toRingHom.comp ((res f.unop).comp ULift.ringEquiv.toRingHom))
  map_id U := by
    ext x
    simp [res]
  map_comp f g := by
    ext x
    simp [res]

variable [IsSepClosed Ω]

/-- 補題D.1 の幾何点における厳密局所環の余極限表示。 -/
abbrev strictRing := (point x).presheafFiber.obj (rings B)

/-- 補題D.1 の任意の近傍の関数の芽。 -/
def sectionGerm {U : B.Etale} (y : (lifts x).obj U) : functions U →+* strictRing x :=
  ((point x).toPresheafFiber U y (rings B)).hom.comp ULift.ringEquiv.symm.toRingHom

/-- 補題D.1 の余極限のすべての元は一つの近傍で表せる。 -/
theorem exists_section (s : strictRing x) :
    ∃ (U : B.Etale) (y : (lifts x).obj U) (a : functions U), sectionGerm x y a = s := by
  obtain ⟨U,y,a,h⟩ := (point x).toPresheafFiber_jointly_surjective (P := rings B) s
  exact ⟨U,y,a.down,h⟩

end SHIGURE.SmallEtale
