import Formal.SHIGURE.Part5.Transport.ModeEvaluation

/-!
# 定理14.5　原始評価の同型への値・事実の指定

## Implementation notes

宣言の圏への関手が忠実な場合に限定しない。指定を加える前の実現と
許可理論との同定を残し、強い持ち上げの底射を許可理論の圏で照合する。
-/

open CategoryTheory
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact.Evaluation

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {C : Type v} [Category.{w} C] {r : J ⥤ Base K} {p : C ⥤ J}
  {D : Evaluation r p} {b : J}

/-- 方式の実現とその原始評価を動かす同型。値と観測の指定は加えない。 -/
structure Change (X : Reading r p D.display) (e : p.obj X.data.obj ≅ b) where
  /-- 新たな実現。 -/
  obj : C
  /-- 全ての原始構造を保つ同型。 -/
  iso : X.data.obj ≅ obj
  /-- 輸送先の理論。 -/
  dest : p.obj obj = b
  /-- どの許可射の上にあるかを記録する。 -/
  base : p.map iso.hom ≫ eqToHom dest = e.hom
  /-- 原始評価における固定係数の担体と全ての元を保つ。 -/
  fixed : Values.Fixes (D.display.values.map iso.hom)

namespace Change

variable {X : Reading r p D.display} {e : p.obj X.data.obj ≅ b} (t : Change X e)

/-- 付随する値写像を含めた底同型。 -/
def underlying (X : Reading r p D.display) (e : p.obj X.data.obj ≅ b) :
    X.data.base ≅ r.obj b := eqToIso X.prescribed ≪≫ r.mapIso e

/-- 原始名と型に関する同定の両経路は一致する。 -/
def choice : Choice X.data (underlying X e) where
  obj := t.obj
  iso := t.iso
  scalar := t.fixed
  same := congrArg (fun k => (r.obj k).lang) t.dest
  over := by
    have hi : X.data.frame.hom.lang =
        (Base.vocabulary K).map (eqToHom X.prescribed.symm) := by
      rw [X.data.fixed, eqToHom_map]
    change (Base.vocabulary K).map (r.map (p.map t.iso.hom)) ≫ _ =
      X.data.frame.hom.lang ≫ (Base.vocabulary K).map (eqToHom X.prescribed ≫ r.map e.hom)
    rw [hi,← CategoryTheory.Functor.map_comp,eqToHom_trans_assoc]
    simp only [eqToHom_refl, Category.id_comp, ← t.base, r.map_comp, eqToHom_map,
      CategoryTheory.Functor.map_comp]

/-- 値と事実の指定を伴う輸送先。 -/
def target : Reading r p D.display where
  data := t.choice.target
  prescribed := congrArg r.obj t.dest.symm

/-- 許可射を保つ指定付き標準同型。 -/
def standard : X ≅ t.target :=
  Reading.iso t.choice.lift (by
    change (eqToHom X.prescribed ≫ r.map e.hom) ≫ eqToHom (congrArg r.obj t.dest.symm) =
      eqToHom X.prescribed ≫ r.map (p.map t.iso.hom)
    rw [← t.base, r.map_comp, eqToHom_map]
    simp)

/-- 許可理論の圏での強い opcartesian 性。 -/
theorem strong : Ariadne.Strong D.projection t.standard.hom :=
  Ariadne.Strong.iso _ _

end Change
end SHIGURE.Transport.Exact.Evaluation
