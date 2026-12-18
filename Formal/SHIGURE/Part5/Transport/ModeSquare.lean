import Formal.SHIGURE.Part5.Transport.ModeRow

/-!
# 設定7.1　テストでの制限と射の同定

## Implementation notes

方式ごとのモデルの型は異なる。各テストで得られる構造が名前の制限に一致し、
実際の射が対応する sort の担体写像であるとき、関手の等式を得る。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.Exact
variable {S T : Signature.{u}} {C : Type v} [Category.{w} C]

/-- 各入力の元で検査する、テストでの引き戻しの同定。 -/
theorem restrict_eq (n : SignatureNames S T) (F : C ⥤ Structure S)
    (G : C ⥤ Structure T)
    (obj : ∀ X, F.obj X = n.restrict (G.obj X))
    (map : ∀ {X Y} (f : X ⟶ Y) s (x : (F.obj X).carrier s),
      HEq ((F.map f).onSort s x) ((G.map f).onSort (n.onSort s) ((eqToHom (obj X)).onSort s x))) :
    F = G ⋙ restrict n := by
  refine CategoryTheory.Functor.ext obj ?_
  intro X Y f
  apply StructureMap.ext
  intro s x
  refine eq_of_heq ((map f s x).trans ?_)
  refine (heq_of_eq (n.restrictStructureMap_apply (G.map f) s
    ((eqToHom (obj X)).onSort s x)).symm).trans ?_
  exact (Row.eq_apply (obj Y).symm s _).symm

/-- 恒等の名前対応による読み出しは元の関手。 -/
theorem restrict_id (F : C ⥤ Structure S) :
    F = F ⋙ restrict (SignatureNames.identity S) := by
  refine restrict_eq _ _ _ (fun X => (SignatureNames.restrict_identity (F.obj X)).symm) ?_
  intro X Y f s x
  have h : (eqToHom (SignatureNames.restrict_identity (F.obj X)).symm).onSort s x = x :=
    eq_of_heq (Row.eq_apply _ _ _)
  exact heq_of_eq (congrArg ((F.map f).onSort s) h.symm)

end SHIGURE.Transport.Exact
