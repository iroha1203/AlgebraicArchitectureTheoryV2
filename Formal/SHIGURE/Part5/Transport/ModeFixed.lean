import Formal.SHIGURE.Part5.Transport.ModeCarrier

/-!
# 定理14.5　元の担体を固定した完全輸送

## Implementation notes

共通の担体への関手のファイバーを取って、すべての射でその成分を恒等にする。
標準表示の同型も座標変更もこのファイバーで構成するので、恒等条件は
実現の射に課される。テストで値を指定する条件は同時に残す。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges
universe u v w j h c d
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M)
  {C : Type c} [Category.{d} C] (G : Carrier M C) (N : C) {a b : J}

/-- 原始事実を指定した実現から固定する担体への関手。 -/
def coefficient : D.Object ⥤ C :=
  Reading.forget _ _ _ ⋙ Total.underlying _ _ ⋙ G.total

/-- 実際の担体とその上の射を同時に固定する。 -/
abbrev Fixed := (D.coefficient G).Fiber N

/-- 指定付き実現から底への射影を制限する。 -/
def fixedProjection : D.Fixed G N ⥤ J := Functor.Fiber.fiberInclusion ⋙ D.projection

variable {N}

/-- 任意の射は担体を固定する。 -/
theorem identity_on_carrier {X Y : D.Fixed G N} (f : X ⟶ Y) :
    G.total.map f.val.arrow.map = eqToHom (X.property.trans Y.property.symm) := by
  letI := f.property
  change (D.coefficient G).map f.val = _
  rw [IsHomLift.fac' (D.coefficient G) (𝟙 N) f.val,Category.id_comp,eqToHom_trans]

/-- 固定係数を動かさない持ち上げだけを取り出す。 -/
def fixedFamily (e : a ≅ b)
    (t : ∀ X : (D.fixedProjection G N).Fiber a, Evaluation.Change X.val.val
      (eqToIso X.property ≪≫ e))
    (h : ∀ X, ∃ p : G.total.obj X.val.val.data.obj = G.total.obj (t X).obj,
      G.total.map (t X).iso.hom = eqToHom p) :
    FiberLift (D.fixedProjection G N) e := by
  let Y (X : (D.fixedProjection G N).Fiber a) : D.Fixed G N :=
    ⟨(t X).target,(h X).choose.symm.trans X.val.property⟩
  let lift (X : (D.fixedProjection G N).Fiber a) :
      (D.coefficient G).IsHomLift (𝟙 N) (t X).standard.hom :=
    IsHomLift.of_fac' _ _ _ X.val.property (Y X).property (by
      rw [Category.id_comp,eqToHom_trans]
      exact (h X).choose_spec)
  let i (X : (D.fixedProjection G N).Fiber a) : X.val ≅ Y X :=
    { hom := ⟨(t X).standard.hom,lift X⟩
      inv := ⟨(t X).standard.inv,by
        letI : (D.coefficient G).IsHomLift (Iso.refl N).hom (t X).standard.hom := lift X
        exact IsHomLift.inv_lift_inv (D.coefficient G) (Iso.refl N) (t X).standard⟩
      hom_inv_id := Subtype.ext (t X).standard.hom_inv_id
      inv_hom_id := Subtype.ext (t X).standard.inv_hom_id }
  exact {
    obj := fun X => ⟨Y X,(t X).dest⟩
    iso := i
    over := fun X => IsHomLift.of_commsq _ _ _ X.property (t X).dest (t X).base }

/-- 逆の名前での引き戻しに伴う同型は、固定担体を動かさない。 -/
theorem canonical_fixed (X : D.Object) (e : X.data.obj.base ≅ b) :
    G.total.map (D.canonical X e).iso.hom = eqToHom (G.same e.inv X.data.obj.fiber).symm := by
  let i := totalCartesianIso M.toPseudoFunctor' e.symm X.data.obj.fiber
  apply (cancel_mono (G.total.map i.hom)).mp
  change G.total.map i.inv ≫ G.total.map i.hom = _
  rw [← CategoryTheory.Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [show G.total.map i.hom = _ from G.cartesian e.symm X.data.obj.fiber,eqToHom_trans,eqToHom_refl]

variable (N)

/-- 固定担体の圏での標準輸送。 -/
def fixedStandard (e : a ≅ b) : FiberLift (D.fixedProjection G N) e :=
  D.fixedFamily G e (fun X => D.canonical X.val.val (eqToIso X.property ≪≫ e))
    (fun X => ⟨_,D.canonical_fixed G X.val.val _⟩)

/-- 固定担体での順逆関手の随伴同値。 -/
def fixedTransport (e : a ≅ b) :
    (D.fixedProjection G N).Fiber a ≌ (D.fixedProjection G N).Fiber b :=
  (D.fixedStandard G N e).equivalence (D.fixedStandard G N e.symm)

end SHIGURE.Transport.Exact.Row
