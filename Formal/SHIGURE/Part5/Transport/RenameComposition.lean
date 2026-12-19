import Formal.SHIGURE.Part5.Transport.RenameFacts

/-!
# 例14.7　完全輸送の合成比較と Atom

## Implementation notes

宣言を含む一般の完全対応について、命題14.6の比較の成分が
二段で運んだ全ての事実を一段で運んだ事実に送ることを示す。
名前だけを動かすときは同じ等式を指定事実の名前の合成で読む。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Rename

variable {I : Type u} {K : I → Type u} {a b c : Base K}
  {X Y Z : Total K (native I)}

/-- 名前の全単射は任意の後続射に対する強い持ち上げを与える。 -/
theorem strong (X : Total K (native I)) {J : Type u} (e : X.base.lang.Index ≃ J) :
    Ariadne.Strong (Total.projection K (native I)) (Native.canonical X (iso X.base e)).lift.hom :=
  (Native.canonical X (iso X.base e)).strong

/-- 全単射を二度作用させた名前。 -/
theorem names_comp {J L : Type u} (e : a.lang.Index ≃ J) (f : J ≃ L) (j : a.lang.Index) :
    (iso a e ≪≫ iso (renamed a e) f).hom.lang.index j = (e.trans f) j := rfl

/-- 二度の輸送では入力の組の全ての座標に合成が作用する。 -/
theorem inputs_comp (e : X ≅ Y) (f : Y ≅ Z)
    {Γ : List X.obj.lang.P.signature.SortType}
    {Δ : List Y.obj.lang.P.signature.SortType}
    {Λ : List Z.obj.lang.P.signature.SortType}
    (xs : Assignment X.obj.model.obj.carrier Γ)
    (h : Γ.map e.hom.map.lang.names.onSort = Δ)
    (k : Δ.map f.hom.map.lang.names.onSort = Λ) :
    Native.mapInputs (e ≪≫ f).hom.map xs
      (by rw [← k,← h,List.map_map]; rfl) =
      Native.mapInputs f.hom.map (Native.mapInputs e.hom.map xs h) k :=
  Native.mapInputs_comp _ _ xs h k _

/-- 命題14.6の標準比較はすべてのグラフ・関係・状態を二段の像から直接の像に移す。 -/
theorem comparison (e : a ≅ b) (f : b ≅ c) (M : (Total.projection K (native I)).Fiber a)
    (t : EvaluationAtom M.val.obj.model.obj) :
    let F := Native.standardLifts e
    let G := Native.standardLifts f
    let H := Native.standardLifts (e ≪≫ f)
    Native.mapFact ((F.comparison G H).hom.app M).val.map
      (facts (G.iso (F.obj M)) (facts (F.iso M) t)) = facts (H.iso M) t := by
  intro F G H
  let A := Total.underlying K (native I) ⋙ Native.facts I
  have h := congrArg A.map (F.comparison_comm G H M)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact congrFun h t

end SHIGURE.Transport.Exact.Rename
