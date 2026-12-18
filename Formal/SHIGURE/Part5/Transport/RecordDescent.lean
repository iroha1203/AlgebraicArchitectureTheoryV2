import Formal.SHIGURE.Part5.Transport.RecordComparison
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionOrders

/-!
# 命題14.6　定理10.6 の二方向の復元との交換

## Implementation notes

宣言と係数の二方向の重なりをもつ局所データに標準比較を読み出してから、
二つの順序で復元する。定理10.6 の比較は局所同定を固定し、記録の比較は
標準射を固定する。両者を同一視せず、両経路の一致を局所同定から証明する。
-/

open CategoryTheory SHIGURE.Transition
noncomputable section
namespace SHIGURE.Transport.Exact.Record
universe u v w t u' v' w' t' a b i j l m i' j' l' m'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]
  {K : Grid C D E H}
  {P : ObjectProperty (Data K.p K.q)} {Q : ObjectProperty (Data K.r K.s)}
  {A : Type a} [Category.{b} A] {I : Type i} [Category.{j} I] {J : Type l} [Category.{m} J]
  {I' : Type i'} [Category.{j'} I'] {J' : Type l'} [Category.{m'} J']
  {S : K.Stage P Q A I J} {T : K.transpose.Stage Q P A I' J'}
  (δ : Grid.Faces S T)

universe o h x y
variable {B : Type o} [Category.{h} B] {M : Type x} [Category.{y} M]
  {p : M ⥤ B} {c d e : B} {f : c ≅ d} {g : d ≅ e}
  (F : FiberLift p f) (G : FiberLift p g) (L : FiberLift p (f ≪≫ g))
  (R : p.Fiber e ⥤ K.Checked P Q) (X : p.Fiber c)

attribute [local instance] Grid.Stage.restrict_isEquivalence

/-- 標準射を固定する任意の輸送比較について、各端点で局所同定を固定する
任意の復元比較と交換する。R は輸送後の記録を重なり付き局所データで読む関手。 -/
theorem descent_exchange (α : F.functor ⋙ G.functor ⟶ L.functor)
    (hα : ∀ Y, (F.iso Y).hom ≫ (G.iso (F.obj Y)).hom ≫ (α.app Y).val = (L.iso Y).hom) :
    let U := R.obj (G.obj (F.obj X))
    let V := R.obj (L.obj X)
    ∀ (s : (S.recover U).obj ≅ (δ.recover U).obj) (t : (S.recover V).obj ≅ (δ.recover V).obj),
      (S.restrict.map s.hom).hom.app ≫ (δ.recover U).localIso.hom.hom.app =
        (S.recover U).localIso.hom.hom.app →
      (S.restrict.map t.hom).hom.app ≫ (δ.recover V).localIso.hom.hom.app =
        (S.recover V).localIso.hom.hom.app →
      (Reconstruction.functor S.recover).map (R.map (α.app X)) ≫ t.hom =
        s.hom ≫ (Reconstruction.functor δ.recover).map
          (R.map ((F.comparison G L).hom.app X)) := by
  intro U V s t hs ht
  have se : s = δ.xi.app U := (δ.unique U).unique hs
    (congrArg (fun a => (K.localFamily P Q).map a) ((S.recover U).xi_comm (δ.recover U)))
  have te : t = δ.xi.app V := (δ.unique V).unique ht
    (congrArg (fun a => (K.localFamily P Q).map a) ((S.recover V).xi_comm (δ.recover V)))
  rw [F.comparison_unique G L α hα, se, te]
  exact δ.xi.hom.naturality _

/-- 大域対象を両軸で制限し、二つの順序で復元したときの比較。
局所データを読む関手は定理10.6 の実際の制限とする。 -/
theorem recover_comparison {q : A ⥤ B}
    (U : FiberLift q f) (V : FiberLift q g) (Z : FiberLift q (f ≪≫ g))
    (Y : q.Fiber c) :
    let h := S.restrict.map ((U.comparison V Z).hom.app Y).val
    (Reconstruction.functor S.recover).map h ≫ δ.xi.hom.app _ =
      δ.xi.hom.app _ ≫ (Reconstruction.functor δ.recover).map h := by
  refine descent_exchange δ U V Z (Functor.Fiber.fiberInclusion ⋙ S.restrict)
    Y (U.comparison V Z).hom (U.comparison_comm V Z) (δ.xi.app _) (δ.xi.app _) ?_ ?_
  · exact congrArg (fun a => (K.localFamily P Q).map a) ((S.recover _).xi_comm (δ.recover _))
  · exact congrArg (fun a => (K.localFamily P Q).map a) ((S.recover _).xi_comm (δ.recover _))

end SHIGURE.Transport.Exact.Record
