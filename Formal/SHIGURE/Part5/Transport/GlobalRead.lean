import Formal.SHIGURE.Part5.Transport.GlobalTests
import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates
import Formal.SHIGURE.Part5.Transport.ModeObservation

/-!
# 構成14.4　実現ごとの値対象全体の取り出し

## Implementation notes

値 sort の数は理論ごとに異なるので、各 sort を読む関手の族を用いる。
原始名による理論変更では、関手の等式から射の制限との交換を得る。
係数への制限と各テストの読み取りは既存の関手との一致で指定する。
-/

open CategoryTheory Opposite
universe u v w j h c d z
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} {T : Type z}
  {C : Type c} [Category.{d} C]

/-- 値 sort ごとに元の担体と担体射を読む。 -/
structure Output (r : J ⥤ Base K) (M : Jᵒᵖ ⥤ Cat.{w,v}) (C : Type c) [Category.{d} C] where
  /-- 値 sort の個別の担体。 -/
  read (a : J) : (r.obj a).lang.V.SortType → M.obj (op a) ⥤ C
  /-- 理論変更で値 sort の名前を指定の対応で変更する。 -/
  square {a b : J} (f : a ⟶ b) (s) :
    (M.map f.op).toFunctor ⋙ read a s = read b ((r.map f).lang.values.onSort s)

namespace Output
variable (D : Output r M C) {a b : J}

/-- 名前の対応による個々の値対象の同一視。 -/
theorem same (f : a ⟶ b) (s) (Y : M.obj (op b)) :
    (D.read a s).obj ((M.map f.op).toFunctor.obj Y) =
      (D.read b ((r.map f).lang.values.onSort s)).obj Y :=
  Functor.congr_obj (D.square f s) Y

/-- 理論変更に沿って値対象の射も同じものを使う。 -/
theorem pull (f : a ⟶ b) (s) {A B : M.obj (op b)} (g : A ⟶ B) :
    (D.read a s).map ((M.map f.op).toFunctor.map g) ≫ eqToHom (D.same f s B) =
      eqToHom (D.same f s A) ≫ (D.read b ((r.map f).lang.values.onSort s)).map g := by
  simpa only [eqToHom_app, CategoryTheory.Functor.comp_map] using
    (eqToHom (D.square f s)).naturality g

/-- 値の族に作用する元の担体写像。 -/
def action {X Y : TotalModel M} (f : X ⟶ Y) (s) :
    (D.read X.base s).obj X.fiber ⟶
      (D.read Y.base ((r.map f.base).lang.values.onSort s)).obj Y.fiber :=
  (D.read X.base s).map f.fiber ≫ eqToHom (D.same f.base s Y.fiber)

/-- 同定の向きに依らず、終域への移動は同じ射の表示を与える。 -/
theorem move_heq {A B B' : C} (f : A ⟶ B) (p : B = B') :
    HEq (f ≫ eqToHom p) f := by
  cases p
  exact heq_of_eq (Category.comp_id _)

/-- 全ての許可射で元の担体の族を取り出す。 -/
def total : TotalModel M ⥤ ValueFamily I C where
  obj X := ⟨(r.obj X.base).lang,fun s => (D.read X.base s).obj X.fiber⟩
  map f := ⟨(r.map f.base).lang,D.action f⟩
  map_id X := by
    refine ValueFamily.Hom.ext ?_ fun s => ?_
    · change (r.map (𝟙 X.base)).lang = _
      rw [r.map_id]
      rfl
    · change HEq (D.action (𝟙 X) s) (𝟙 _)
      simp only [action,Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
        CategoryTheory.Functor.toPseudoFunctor'_mapId,eqToIso.inv,Cat.eqToHom_app,
        eqToHom_map,eqToHom_trans]
      exact (show ∀ {A B : C} (p : A = B), HEq (eqToHom p) (𝟙 A) from
        by intro A B p; cases p; rfl) _
  map_comp f g := by
    refine ValueFamily.Hom.ext ?_ fun s => ?_
    · change (r.map (f.base ≫ g.base)).lang = _
      rw [r.map_comp]
      rfl
    · change HEq (D.action (f ≫ g) s)
        (D.action f s ≫ D.action g ((r.map f.base).lang.values.onSort s))
      simp only [action,Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        CategoryTheory.Functor.toPseudoFunctor'_mapComp,eqToIso.inv,Cat.eqToHom_app,
        CategoryTheory.Functor.map_comp,eqToHom_map,Category.assoc,eqToHom_trans]
      rw [← Category.assoc (eqToHom (D.same f.base _ _)), ← D.pull f.base s g.fiber,
        Category.assoc,eqToHom_trans,← Category.assoc,← Category.assoc]
      exact (move_heq _ _).trans (move_heq _ _).symm

end Output
end SHIGURE.Transport.Exact.Row
