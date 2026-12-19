import Formal.SHIGURE.Part5.Transport.ContextSquare
import Formal.SHIGURE.Part5.Transport.SolutionFixed

/-!
# 定理14.10　制限・係数変更と固定同定の整合

## Implementation notes

二つの経路で抽出した図式の比較を各頂点で指定する。
固定図式の同定は元の記録から運ぶので、解の比較がその同定を
保つことは意味圏の比較の自然性で導ける。
-/

open CategoryTheory CategoryTheory.Functor
universe u v i m w u' v' i' m' w' u'' v'' i'' m'' w'' u''' v''' i''' m''' w'''
noncomputable section
namespace SHIGURE.Transport.Solution.Route

variable {X : Stage.{u,v,i,m,w}} {Y : Stage.{u',v',i',m',w'}}
    {Z : Stage.{u'',v'',i'',m'',w''}} {T : Stage.{u''',v''',i''',m''',w'''}}
    {f : Route X Y} {g : Route Y T} {k : Route X Z} {l : Route Z T}
    (hf : f.Valid) (hg : g.Valid) (hk : k.Valid) (hl : l.Valid)
    {q : Comparison (f.thenDo g) (k.thenDo l)} (w : Commutes q)

universe a b a' b' d h
variable {A : Type a} [Category.{b} A] {A' : Type a'} [Category.{b'} A']
    {K : Type d} [Category.{h} K] {F G : A ⥤ A'} (μ : F ≅ G)
    {P : X.C ⥤ (K ⥤ A)} {Q : T.C ⥤ (K ⥤ A')}
    (e : (f.thenDo g).L ⋙ Q ≅ P ⋙ (whiskeringRight K A A').obj F)
    (e' : (k.thenDo l).L ⋙ Q ≅ P ⋙ (whiskeringRight K A A').obj G)

/-- 設定14.9(4) の固定図式の成分条件から、運んだ同定の可換式を得る。 -/
theorem square_fixed
    (components : ∀ c j, (Q.map (q.records.hom.app c)).app j ≫ (e'.hom.app c).app j =
      (e.hom.app c).app j ≫ μ.hom.app ((P.obj c).obj j))
    (d : K ⥤ A) (α : P ≅ (Functor.const X.C).obj d) (x : X.Sol) (j : K) :
    (Q.map ((squareIso hf hg hk hl w).hom.app x).fst.fst).app j ≫
        ((fixedIdentification _ G e' d α).hom.app x.fst.fst).app j =
      ((fixedIdentification _ F e d α).hom.app x.fst.fst).app j ≫ μ.hom.app (d.obj j) := by
  rw [squareIso_fst, fixedIdentification_hom_app, fixedIdentification_hom_app,
    ← Category.assoc, components, Category.assoc, Category.assoc]
  exact congrArg ((e.hom.app x.fst.fst).app j ≫ ·)
    (μ.hom.naturality ((α.hom.app x.fst.fst).app j)).symm

end SHIGURE.Transport.Solution.Route
