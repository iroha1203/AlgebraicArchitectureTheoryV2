import Formal.SHIGURE.Part5.Transport.ContextAlong

/-!
# 定理14.10　宣言制限・係数変更と証人の組

## Implementation notes

設定14.9(1) の組を葉の位置で射影し、同じ型の反復も左右で区別する。
全射影で値が決まるので、組の比較は各位置での同型の族で表せる。
記録の同型に任意関数 Rules.witness を作用させることはできない。
そこで四辺の証人保存式で各経路の記録から葉を取り出し、設定14.9(4)
の型ごとの指定比較を挟む。二段目の入力は一段目の記録の葉と同定する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe b h u v w z
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {W : Witness S} {i : S.TypeName}

/-- 設定14.9(1) の証人の組で、型 i の一つの出現を指定する。 -/
inductive Witness.Leaf (i : S.TypeName) : Witness S → Type u where
  /-- 単一の証人。 -/
  | here : Leaf i (.atom i)
  /-- 対の左成分にある葉。 -/
  | left {a b} : Leaf i a → Leaf i (.pair a b)
  /-- 対の右成分にある葉。 -/
  | right {a b} : Leaf i b → Leaf i (.pair a b)

namespace Witness.Leaf

/-- 証人の組から指定した出現の値を読む。 -/
def get (R : RuleData.{u,v} S) : {W : Witness S} → Leaf i W → W.Value R → R.Data i
  | _, .here, x => x
  | _, .left p, x => p.get R x.1
  | _, .right p, x => p.get R x.2

/-- 空の組を含め、各葉での検査で証人全体を判定できる。 -/
theorem value_ext {R : RuleData.{u,v} S} {x y : W.Value R}
    (e : ∀ {i} (p : Leaf i W), p.get R x = p.get R y) : x = y := by
  induction W with
  | empty => cases x; cases y; rfl
  | atom i => exact e .here
  | pair a b ha hb =>
    exact Prod.ext (ha fun p => e (.left p)) (hb fun p => e (.right p))

/-- 設定14.9(1) の組の作用を射影するとその葉の型写像になる。 -/
theorem get_map {A D : RuleData.{u,v} S} (p : Leaf i W) (θ : RuleMap A D)
    (x : W.Value A) : p.get D (W.map θ x) = θ.onData i (p.get A x) := by
  induction p with
  | here => rfl
  | left _ ih => exact ih x.1
  | right _ ih => exact ih x.2

/-- 二辺に沿って運んだ記録の葉を、元の葉の像と同定する。 -/
theorem path {A C D : RuleData.{u,v} S}
    [Groupoid.{w} (A.Data S.outputType)] [Groupoid.{w} (C.Data S.outputType)]
    [Groupoid.{w} (D.Data S.outputType)]
    {I : Rules.{u,v,w,z} A W} {J : Rules.{u,v,w,z} C W} {K : Rules.{u,v,w,z} D W}
    (p : Leaf i W) (r : Reading I J) (s : Reading J K) (x : A.Data S.outputType)
    {y : A.Data i} (e : p.get A (I.witness x) = y) :
    p.get D (K.witness (s.raw.obj (r.raw.obj x))) = s.θ.onData i (r.θ.onData i y) := by
  change p.get D (K.witness (s.θ.onData _ (r.θ.onData _ x))) = _
  rw [s.witnesses,r.witnesses,p.get_map,p.get_map,e]

end Witness.Leaf

namespace Grid

variable {B : Type b} [Category.{h} B]
    {R R' : B → RuleData.{u,v} S}
    [∀ a i, Groupoid.{w} ((R a).Data i)] [∀ a i, Groupoid.{w} ((R' a).Data i)]
    [∀ a i, Groupoid.{w} ((R a).Parameter i)] [∀ a i, Groupoid.{w} ((R' a).Parameter i)]
    {H : ∀ a, Rules.{u,v,w,z} (R a) W} {H' : ∀ a, Rules.{u,v,w,z} (R' a) W}
    {U : Vertical H} {V : Vertical H'} (G : Grid U V)
    {a b c : B} (p : Witness.Leaf i W)

/-- 定理14.10 第四段階。両経路の記録に実際に付随する証人の全成分を比較する。 -/
def witnessIso (f : a ⟶ b) (x : (R a).Data S.outputType) :
    p.get (R' b) ((H' b).witness ((G.across b).read.raw.obj ((U.step f).read.raw.obj x))) ≅
      p.get (R' b) ((H' b).witness ((V.step f).read.raw.obj ((G.across a).read.raw.obj x))) :=
  eqToIso (p.path (U.step f).read (G.across b).read x rfl) ≪≫
    ((G.types i).η f).app (p.get (R a) ((H a).witness x)) ≪≫
    (eqToIso (p.path (G.across a).read (V.step f).read x rfl)).symm

/-- 合成時の入力 y に合わせて実際の証人比較の両端を型写像の表示に戻す。 -/
def witnessArrow (f : a ⟶ b) (x : (R a).Data S.outputType)
    {y : (R a).Data i} (e : p.get (R a) ((H a).witness x) = y) :
    (G.across b).θ.onData i ((U.step f).θ.onData i y) ⟶
      (V.step f).θ.onData i ((G.across a).θ.onData i y) :=
  eqToHom (p.path (U.step f).read (G.across b).read x e).symm ≫
    (G.witnessIso p f x).hom ≫ eqToHom (p.path (G.across a).read (V.step f).read x e)

/-- 比較の指定は各型の η と一致する。比較の一意性は使わない。 -/
theorem witnessArrow_eq (f : a ⟶ b) (x : (R a).Data S.outputType)
    {y : (R a).Data i} (e : p.get (R a) ((H a).witness x) = y) :
    G.witnessArrow p f x e = ((G.types i).η f).hom.app y := by
  subst y
  simp [witnessArrow,witnessIso]

/-- 設定14.9(4) の型の単位条件から証人の各成分の単位条件を得る。 -/
theorem witness_unit (x : (R a).Data S.outputType) :
    G.witnessArrow p (𝟙 a) x rfl ≫
      ((V.types i).unit a).hom.app ((G.across a).θ.onData i (p.get (R a) ((H a).witness x))) =
      ((G.across a).types i).act.map
        (((U.types i).unit a).hom.app (p.get (R a) ((H a).witness x))) := by
  rw [G.witnessArrow_eq]
  exact (G.types i).one a _

/-- 二段目の記録から取り出した葉は一段目の型写像の像である。 -/
theorem step_leaf (U : Vertical H) (f : a ⟶ b) (x : (R a).Data S.outputType) :
    p.get (R b) ((H b).witness ((U.step f).read.raw.obj x)) =
      (U.step f).θ.onData i (p.get (R a) ((H a).witness x)) := by
  change p.get (R b) ((H b).witness ((U.step f).θ.onData _ x)) = _
  rw [(U.step f).witnesses,p.get_map]

/-- 定理14.10 第四段階。二段目には実際の中間記録の証人比較を使う。 -/
theorem witness_comp (f : a ⟶ b) (g : b ⟶ c) (x : (R a).Data S.outputType) :
    G.witnessArrow p (f ≫ g) x rfl ≫
      ((V.types i).comp f g).hom.app ((G.across a).θ.onData i (p.get (R a) ((H a).witness x))) =
      ((G.across c).types i).act.map
          (((U.types i).comp f g).hom.app (p.get (R a) ((H a).witness x))) ≫
        G.witnessArrow p g ((U.step f).read.raw.obj x) (step_leaf p U f x) ≫
        ((V.step g).types i).act.map (G.witnessArrow p f x rfl) := by
  rw [G.witnessArrow_eq,G.witnessArrow_eq,G.witnessArrow_eq]
  exact (G.types i).two f g _

end Grid
end SHIGURE.Transport.Solution
