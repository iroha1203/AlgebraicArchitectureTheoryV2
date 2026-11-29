import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleLinearReadout

/-! # Original atlas readings under vertical transport and equivariant maps -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
universe u
/-- The quasi-coherent fibers carry local readings through vertical transport and equivariant
maps. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Full faithfulness recovers a global descent isomorphism with the prescribed original
component readings. -/
private theorem atlasFFPreimageIso_component {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} (f : ∀ i, X i ⟶ S)
    (ff : (P.toDescentData f).FullyFaithful) {M N : P.obj (.mk (op S))}
    {D E : P.DescentData f} (a : (P.toDescentData f).obj M ≅ D)
    (k : D ≅ E) (b : (P.toDescentData f).obj N ≅ E) (i : ι) :
    (P.map (f i).op.toLoc).toFunctor.map (ff.preimageIso (a ≪≫ k ≪≫ b.symm)).hom ≫
      b.hom.hom i = a.hom.hom i ≫ k.hom.hom i := by
  have h : (P.toDescentData f).map (ff.preimageIso (a ≪≫ k ≪≫ b.symm)).hom ≫ b.hom =
      a.hom ≫ k.hom := by
    change (P.toDescentData f).map (ff.preimage _) ≫ b.hom = _
    rw [ff.map_preimage]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, b.inv_hom_id, Category.comp_id]
  exact congrArg (fun z : (P.toDescentData f).obj M ⟶ E => z.hom i) h

/-- Two commuting comparison squares remain compatible after adjoining the native linear
readout. -/
private theorem atlasNaturalLinearReading {C : Type*} [Category C]
    {S T U V L R : C} (m : S ⟶ T) (b : T ⟶ U) (cb : U ⟶ R)
    (a : S ⟶ V) (k : V ⟶ U) (ca : V ⟶ L) (r : L ⟶ R)
    (hm : m ≫ b = a ≫ k) (hk : k ≫ cb = ca ≫ r) :
    m ≫ (b ≫ cb) = (a ≫ ca) ≫ r := by
  rw [← Category.assoc, hm]
  simp only [Category.assoc]
  rw [hk]

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Effective transport keeps the original atlas source on every cover component. -/
theorem descendedTransportIso_local (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {t : F.obj (.mk (op T.base))}
    (e : T.fiber ≅ t) (i : s.cover.I₀) :
    (Q.map (s.cover.f i).op.toLoc).toFunctor.map (s.descendedTransportIso A e).hom ≫
      ((s.transport e).descendedModuleComparison A).hom.hom i =
        (s.descendedModuleComparison A).hom.hom i := by
  have h := atlasFFPreimageIso_component Q s.cover.f
    (fppfModuleComparison_fullyFaithful s.cover)
    (s.descendedModuleComparison A) (s.transportDataIso A e)
    ((s.transport e).descendedModuleComparison A) i
  rewrite [s.transportDataIso_hom A e i] at h
  exact h.trans (Category.comp_id _)

/-- Vertical point transport retains each original linear atlas reading. -/
theorem descendedTransportIso_linearTestAt (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {t : F.obj (.mk (op T.base))}
    (e : T.fiber ≅ t) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (Q.map q.op.toLoc).toFunctor.map (s.descendedTransportIso A e).hom ≫
      ((s.transport e).linearTestIsoAt A q i a ha r hr).hom =
        (s.linearTestIsoAt A q i a ha r hr).hom := by
  have h := atlasDescentMap_test Q (s.descendedModuleComparison A)
    ((s.transport e).descendedModuleComparison A) (s.descendedTransportIso A e).hom
    (s.transportDataIso A e).hom (fun i => by
      rewrite [s.transportDataIso_hom A e i]
      exact (s.descendedTransportIso_local A e i).trans (Category.comp_id _).symm) q i a ha
  rewrite [s.transportDataIso_hom A e i] at h
  have hi := CategoryTheory.Functor.map_id (Q.map a.op.toLoc).toFunctor
    ((Q.map (s.leg i).op.toLoc).toFunctor.obj A.module)
  have h' := h.trans ((congrArg ((s.descendedTestIso A q i a ha).hom ≫ ·) hi).trans
    (Category.comp_id _))
  exact (Category.assoc
    ((Q.map q.op.toLoc).toFunctor.map (s.descendedTransportIso A e).hom)
    (((s.transport e).descendedTestIso A q i a ha).hom)
    ((Q.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hr)).inv.toNatTrans.app A.module)).symm.trans
    (congrArg (· ≫ (Q.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hr)).inv.toNatTrans.app A.module) h')

/-- Every descended equivariant map retains its original atlas map on
arbitrary linear chart readings. -/
theorem descendedMap_linearTestAt (s : StackAtlasLocalLifts F x T)
    {A B : StackAtlasModuleAction F x} (m : StackAtlasModuleAction.Hom A B)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (Q.map q.op.toLoc).toFunctor.map (s.descendedMap m) ≫
      (s.linearTestIsoAt B q i a ha r hr).hom =
    (s.linearTestIsoAt A q i a ha r hr).hom ≫ (Q.map r.op.toLoc).toFunctor.map m.hom := by
  have h := atlasDescentMap_test Q (s.descendedModuleComparison A)
    (s.descendedModuleComparison B) (s.descendedMap m) (s.moduleDescentMap m)
    (s.descendedMap_local m) q i a ha
  exact atlasNaturalLinearReading
    ((Q.map q.op.toLoc).toFunctor.map (s.descendedMap m))
    ((s.descendedTestIso B q i a ha).hom)
    ((Q.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hr)).inv.toNatTrans.app B.module)
    ((s.descendedTestIso A q i a ha).hom)
    ((Q.map a.op.toLoc).toFunctor.map ((Q.map (s.leg i).op.toLoc).toFunctor.map m.hom))
    ((Q.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hr)).inv.toNatTrans.app A.module)
    ((Q.map r.op.toLoc).toFunctor.map m.hom) h
    (Q.mapComp'_inv_naturality (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hr) m.hom)

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
