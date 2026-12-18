import Formal.SHIGURE.Part5.Transport.ModeComposition
import Formal.SHIGURE.Part5.Transport.ModeLift

/-!
# 構成14.4・定理14.5　許可理論上での標準再添字づけ

## Implementation notes

理論の逆の名前に沿う第7章の Cartesian 射は、引き戻した実現での恒等射を持つ。
その成分から係数の固定を導き、選ばれた評価事実と値を運ぶ。
標準射の底は元の許可同型であり、任意の許可された後続射に対して強い。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M) {a b : J}

/-- 理論変更を伴う実現、値、実際の原始評価事実。 -/
abbrev Object := Reading r (forget M) D.evaluation.display

/-- 許可理論への射影。 -/
abbrev projection := D.evaluation.projection

/-- Cartesian 射は係数の型と各元をそのまま引き戻す。 -/
theorem cartesian_fixed (e : a ≅ b) (Y : M.obj (op b)) :
    Values.Fixes (D.evaluation.display.values.map
      (totalCartesianIso M.toPseudoFunctor' e Y).hom) := by
  apply (Values.fixes_read (D.evaluation.functor.map
    (totalCartesianIso M.toPseudoFunctor' e Y).hom)).mpr
  intro i
  let s := (r.obj a).lang.embed.val.onSort ((r.obj a).lang.coeff i)
  have he : (r.map e.hom).lang.names.onSort s =
      (r.obj b).lang.embed.val.onSort ((r.obj b).lang.coeff i) :=
    (congrArg (fun f => f.onSort ((r.obj a).lang.coeff i))
      (r.map e.hom).lang.include_values).trans
        (congrArg (r.obj b).lang.embed.val.onSort ((r.map e.hom).lang.coeff i))
  refine ⟨(congrArg (fun A => A.carrier s) (D.reduct e.hom Y)).trans
    (congrArg ((D.read b).obj Y).carrier he),fun x => ?_⟩
  refine (D.state_apply (totalCartesianIso M.toPseudoFunctor' e Y).hom s x).trans ?_
  change HEq (((D.read a).map (𝟙 ((M.map e.hom.op).toFunctor.obj Y))).onSort s x) x
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- 元の実現を逆の許可射で引き戻す標準表示。 -/
def canonical (X : D.Object) (e : X.data.obj.base ≅ b) : Evaluation.Change X e where
  obj := ⟨b,(M.map e.inv.op).toFunctor.obj X.data.obj.fiber⟩
  iso := (totalCartesianIso M.toPseudoFunctor' e.symm X.data.obj.fiber).symm
  dest := rfl
  base := by
    rw [eqToHom_refl, Category.comp_id]
    exact totalCartesianIso_inv_base _ _ _
  fixed := Values.Fixes.inv (D.evaluation.display.values.mapIso
    (totalCartesianIso M.toPseudoFunctor' e.symm X.data.obj.fiber))
    (D.cartesian_fixed e.symm X.data.obj.fiber)

/-- 実現の標準射の一意的因子分解。 -/
theorem bijective (X : D.Object) (e : X.data.obj.base ≅ b) (Z : D.Object)
    (v : b ⟶ Z.data.obj.base) :
    Function.Bijective (Ariadne.precompLift D.projection
      (D.canonical X e).standard.hom (Z := Z) v) :=
  (Ariadne.strong_iff D.projection (D.canonical X e).standard.hom).mp
    (D.canonical X e).strong Z v

/-- 原始座標を選び直す場合にも共通のファイバーで使う同型。 -/
def atSource (e : a ≅ b) (X : D.projection.Fiber a) : X.val.data.obj.base ≅ b :=
  eqToIso X.property ≪≫ e

/-- 全てのファイバーの対象に対して選んだ持ち上げ。 -/
def family (e : a ≅ b)
    (c : ∀ X : D.projection.Fiber a, Evaluation.Change X.val (D.atSource e X)) :
    FiberLift D.projection e where
  obj X := ⟨(c X).target,(c X).dest⟩
  iso X := (c X).standard
  over X := IsHomLift.of_commsq D.projection _ _ X.property (c X).dest (c X).base

/-- 同一の係数における全実現の名前替え。 -/
def standard (e : a ≅ b) : FiberLift D.projection e :=
  D.family e fun X => D.canonical X.val (D.atSource e X)

/-- 実際の引き戻しを使った順逆関手の随伴同値。 -/
def transport (e : a ≅ b) : D.projection.Fiber a ≌ D.projection.Fiber b :=
  (D.standard e).equivalence (D.standard e.symm)

end SHIGURE.Transport.Exact.Row
