import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-!
# 定理14.10　評価条件による制限と圏同値

## Implementation notes

構成8.8 の第二の引き戻しでは、比較射に沿って評価値が一致する。
したがって第一射影の充満忠実性は `evaluatedHomEquiv` で表せる。
値写像には単射性を課さない。本質的全射性の証明では
固定同定付き記録を先に戻し、その評価値が許容されることを反映性から導く。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges
universe u v w u' v' w'

namespace SHIGURE.Transport.Solution

/-- 構成8.8 の評価条件が部分集合であることから、固定同定付き記録の間の
比較射を一意に持ち上げる。定理14.10 の充満忠実性に用いる。 -/
private noncomputable def fullyFaithfulEvaluationProjection
    {X : Type u} [Groupoid.{v} X] {E : Type w} (e : X ⥤ Discrete E) (V : Set E) :
    (CategoricalPullback.π₁ _ _ : EvaluatedFiber e V ⥤ X).FullyFaithful where
  preimage {x y} f := evaluatedHomEquiv e V x y f
  map_preimage _ := rfl
  preimage_map {x y} f := (evaluatedHomEquiv e V x y).apply_symm_apply f

/-- 定理14.10 の圏同値判定のうち、評価条件を課す段階。
固定同定付き記録の圏同値 `G` と、設定14.9 の評価条件の保存から得る
解族関手 `H` を第一射影上で比較する。評価条件の反映は `G` の像でのみ使う。 -/
theorem evaluation_equivalence
    {X : Type u} {Y : Type u'} [Groupoid.{v} X] [Groupoid.{v'} Y]
    {E : Type w} {E' : Type w'} {e : X ⥤ Discrete E} {e' : Y ⥤ Discrete E'}
    {V : Set E} {V' : Set E'} (G : X ⥤ Y) [G.IsEquivalence]
    (H : EvaluatedFiber e V ⥤ EvaluatedFiber e' V')
    (h : H ⋙ CategoricalPullback.π₁ _ _ ≅ CategoricalPullback.π₁ _ _ ⋙ G)
    (reflect : ∀ x, (e'.obj (G.obj x)).as ∈ V' → (e.obj x).as ∈ V) :
    H.IsEquivalence := by
  let p := fullyFaithfulEvaluationProjection e V
  let q := fullyFaithfulEvaluationProjection e' V'
  letI := q.faithful
  have ff : H.FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful
      ((p.comp (Functor.FullyFaithful.ofFullyFaithful G)).ofIso h.symm)
  refine ⟨ff.faithful, ff.full, ⟨?_⟩⟩
  intro y
  have hx : (e.obj (G.objPreimage y.fst)).as ∈ V := by
    apply reflect
    rw [Discrete.eq_of_hom (e'.map (G.objObjPreimageIso y.fst).hom),
      Discrete.eq_of_hom y.iso.hom]
    exact y.snd.as.property
  let x := (includeGoodEvaluation e V).obj ⟨G.objPreimage y.fst, hx⟩
  exact ⟨x, ⟨q.preimageIso (X := H.obj x) (Y := y) (h.app x ≪≫ G.objObjPreimageIso y.fst)⟩⟩

end SHIGURE.Transport.Solution
