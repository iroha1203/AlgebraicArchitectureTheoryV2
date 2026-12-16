import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverModels

/-! # The carrier descent data of the tensor mode in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.TensorCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor Opposite SchemeDescent RealizationFamilies
universe u v
variable {sig : Signature.{u}} {X Y Z : Scheme.{u}}

/-- Forget the operations at one specified sort without a rank condition. -/
def carrierFunctor (X : Scheme.{u}) (s : sig.SortType) :
    QuasiCoherentSchemeTensorStructure X sig ⥤
      quasiCoherentModulesPseudofunctor.obj (.mk (op X)) where
  obj A := ⟨A.obj.carrier s, A.property s⟩
  map h := ObjectProperty.homMk (h.hom.onSort s)
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

/-- Carrier projection of the structured pseudofunctor composition constraint. -/
private theorem tensor_mapComp'_hom_carrier
    {A B C : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (eq : f ≫ g = fg)
    (M : (models sig).obj A) (s : sig.SortType) :
    (((models sig).mapComp' f g fg eq).hom.toNatTrans.app M).hom.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f g fg eq).hom.toNatTrans.app
        ((carrierFunctor (sig := sig) A.as.unop s).obj M)).hom := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  cases f
  cases g
  rfl

/-- Carrier projection of the inverse structured composition constraint. -/
private theorem tensor_mapComp'_inv_carrier
    {A B C : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (eq : f ≫ g = fg)
    (M : (models sig).obj A) (s : sig.SortType) :
    (((models sig).mapComp' f g fg eq).inv.toNatTrans.app M).hom.onSort s =
      ((quasiCoherentModulesPseudofunctor.mapComp' f g fg eq).inv.toNatTrans.app
        ((carrierFunctor (sig := sig) A.as.unop s).obj M)).hom := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  cases f
  cases g
  rfl

/-- Carrier projection commutes with the actual overlap pullback of a map. -/
private theorem tensor_pullHom_carrier
    {X₁ X₂ Y Y' : Scheme.{u}}
    {M : QuasiCoherentSchemeTensorStructure X₁ sig} {N : QuasiCoherentSchemeTensorStructure X₂ sig}
    {p : Y ⟶ X₁} {q : Y ⟶ X₂}
    (m : (schemeStructurePullbackFunctor p).obj M ⟶
      (schemeStructurePullbackFunctor q).obj N)
    (g : Y' ⟶ Y) (gp : Y' ⟶ X₁) (gq : Y' ⟶ X₂)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) (s : sig.SortType) :
    (pullHom (F := models sig) m g gp gq hp hq).hom.onSort s =
      (pullHom (F := quasiCoherentModulesPseudofunctor)
        (M₁ := (carrierFunctor (sig := sig) X₁ s).obj M)
        (M₂ := (carrierFunctor (sig := sig) X₂ s).obj N)
        (f₁ := p) (f₂ := q) (ObjectProperty.homMk (m.hom.onSort s)) g gp gq hp hq).hom := by
  change
    (((models sig).mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc _).hom.toNatTrans.app M).hom.onSort s ≫
      (Scheme.Modules.pullback g).map (m.hom.onSort s) ≫
      (((models sig).mapComp' q.op.toLoc g.op.toLoc gq.op.toLoc _).inv.toNatTrans.app N).hom.onSort s = _
  rw [tensor_mapComp'_hom_carrier, tensor_mapComp'_inv_carrier]
  rfl

/-- The actual carrier at one sort of structured descent data, including
all transition maps on the original overlap test objects. -/
def carrierData {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : Tests sig cover) (s : sig.SortType) :
    FppfModuleDescentData cover where
  obj i := (carrierFunctor (sig := sig) (cover.X i) s).obj (D.obj i)
  hom _ q _ _ p r hp hr := ObjectProperty.homMk ((D.hom q p r hp hr).hom.onSort s)
  pullHom_hom _ _ g q q' eq _ _ p r hp hr gp gr hgp hgr := by
    apply ObjectProperty.hom_ext
    rw [← tensor_pullHom_carrier _ g gp gr hgp hgr s]
    exact congrArg (fun m => m.hom.onSort s) (D.pullHom_hom g q q' eq p r hp hr gp gr hgp hgr)
  hom_self _ q _ p hp := ObjectProperty.hom_ext _
    (congrArg (fun m => m.hom.onSort s) (D.hom_self q p hp))
  hom_comp _ q _ _ _ p r t hp hr ht := ObjectProperty.hom_ext _
    (congrArg (fun m => m.hom.onSort s) (D.hom_comp q p r t hp hr ht))

/-- Carrier families for the operation descent theorem, indexed by the original cover. -/
abbrev localCarrier {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D : Tests sig cover) (i : cover.I₀) :
    sig.SortType → (cover.X i).Modules :=
  (D.obj i).obj.carrier

/-- Read an overlap carrier map through the thin quasi-coherent datum,
so applying the operation descent API retains no primitive-structure parameters. -/
abbrev transition {X : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : Tests sig cover) :
    ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (_hp : p ≫ cover.f i = q) (_hr : r ≫ cover.f j = q) (s : sig.SortType),
      (Scheme.Modules.pullback p).obj (localCarrier cover D i s) ⟶
        (Scheme.Modules.pullback r).obj (localCarrier cover D j s) :=
  fun {_Y} q {_i _j} p r hp hr s =>
    ((carrierData cover D s).hom q p r hp hr).hom

/-- The canonical structured transition has the canonical module transition on each carrier. -/
theorem tensor_canonical_hom_carrier
    {X Y : Scheme.{u}} {I : Type v} {U : I → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    (A : QuasiCoherentSchemeTensorStructure X sig) (q : Y ⟶ X) {i j : I}
    (p : Y ⟶ U i) (r : Y ⟶ U j) (hp : p ≫ f i = q) (hr : r ≫ f j = q)
    (s : sig.SortType) :
    ((((models sig).toDescentData f).obj A).hom q p r hp hr).hom.onSort s =
      (((quasiCoherentModulesPseudofunctor.toDescentData f).obj
        ((carrierFunctor (sig := sig) X s).obj A)).hom q p r hp hr).hom := by
  change
    (((models sig).mapComp' (f i).op.toLoc p.op.toLoc q.op.toLoc _).inv.toNatTrans.app A).hom.onSort s ≫
      (((models sig).mapComp' (f j).op.toLoc r.op.toLoc q.op.toLoc _).hom.toNatTrans.app A).hom.onSort s = _
  rw [tensor_mapComp'_inv_carrier, tensor_mapComp'_hom_carrier]
  rfl

end SHIGURE.TensorCover
