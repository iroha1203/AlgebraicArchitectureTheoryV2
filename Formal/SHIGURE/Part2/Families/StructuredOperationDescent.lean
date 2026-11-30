import Formal.SHIGURE.Part2.Families.SchemeRealizations
import Formal.SHIGURE.Part2.Schemes.Effective.FppfStack

/-! # Descending primitive operations through actual module descent

The source of each primitive operation is the ordered finite tensor of
its carriers. The canonical tensor pullback comparison transports the
original local operations to compatible module maps; full faithfulness
of the quasi-coherent comparison then recovers their unique global map.
The empty list uses the same unit comparison as nullary operations.
-/

namespace SHIGURE.RealizationFamilies

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

noncomputable section
universe u v

/-- API for ordered tensor inputs: carrier isomorphisms induce the actual
functorial tensor isomorphism, including the empty tensor. -/
def tensorModulesIso {X : Scheme.{u}} {S : Type u} {E F : S → X.Modules}
    (e : ∀ s, E s ≅ F s) (ss : List S) : tensorModules E ss ≅ tensorModules F ss where
  hom := tensorModulesMap (fun s => (e s).hom) ss
  inv := tensorModulesMap (fun s => (e s).inv) ss
  hom_inv_id := by
    rw [← tensorModulesMap_comp]
    simp only [Iso.hom_inv_id]
    exact tensorModulesMap_id E ss
  inv_hom_id := by
    rw [← tensorModulesMap_comp]
    simp only [Iso.inv_hom_id]
    exact tensorModulesMap_id F ss

/-- Keep the actual composite equation opaque when reading pseudofunctor comparisons. -/
private theorem opCompositionProof {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (eq : g ≫ f = q) : f.op.toLoc ≫ g.op.toLoc = q.op.toLoc := by
  subst q
  rfl

/-- Read the canonical transition at an abstract pseudofunctor before specializing to module sheaves. -/
private theorem canonicalHom_eq
    (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1})
    {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X) (M : F.obj (.mk (op X)))
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    (h1 : (cover.f i).op.toLoc ≫ p.op.toLoc = q.op.toLoc)
    (h2 : (cover.f j).op.toLoc ≫ r.op.toLoc = q.op.toLoc) :
    (((F.toDescentData cover.f).obj M).hom q p r hp hr) =
      (F.mapComp' (cover.f i).op.toLoc p.op.toLoc q.op.toLoc h1).inv.toNatTrans.app M ≫
      (F.mapComp' (cover.f j).op.toLoc r.op.toLoc q.op.toLoc h2).hom.toNatTrans.app M := by
  simp only [Pseudofunctor.toDescentData_obj, DescentData.ofObj_hom]

/-- The full-subcategory forgetful functor preserves the underlying composition. -/
private theorem underlying_comp {C : Type (u+1)} [Category.{u} C]
    (P : ObjectProperty C) {A B D : P.FullSubcategory} (a : A ⟶ B) (b : B ⟶ D) :
    (a ≫ b).hom = a.hom ≫ b.hom := rfl

/-- The actual canonical module transition from the comparison functor. -/
def canonicalModuleTransition {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : X.Modules) (hM : IsQuasiCoherentModule M) (q : Y ⟶ X)
    {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback (cover.f i)).obj M) ⟶
      (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (cover.f j)).obj M) :=
  (((fppfModuleComparison cover).obj ⟨M, hM⟩).hom q p r hp hr).hom

/-- Formula for the canonical transition with specified composite proofs. -/
theorem canonicalModuleTransition_eq {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : X.Modules) (hM : IsQuasiCoherentModule M) (q : Y ⟶ X)
    {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover M hM q p r hp hr =
      ((quasiCoherentModulesPseudofunctor.mapComp' (cover.f i).op.toLoc p.op.toLoc q.op.toLoc
        (opCompositionProof (cover.f i) p q hp)).inv.toNatTrans.app ⟨M,hM⟩).hom ≫
      ((quasiCoherentModulesPseudofunctor.mapComp' (cover.f j).op.toLoc r.op.toLoc q.op.toLoc
        (opCompositionProof (cover.f j) r q hr)).hom.toNatTrans.app ⟨M,hM⟩).hom := by
  have h := canonicalHom_eq quasiCoherentModulesPseudofunctor cover ⟨M,hM⟩ q p r hp hr
    (opCompositionProof (cover.f i) p q hp) (opCompositionProof (cover.f j) r q hr)
  exact (congrArg (fun m => m.hom) h).trans
    (underlying_comp (fun N : Y.Modules => IsQuasiCoherentModule N) _ _)

/-- Categorical composition comparisons transport a commuting square through a right inverse. -/
private theorem comparison_square {C : Type (u+1)} [Category.{u} C]
    {A B A' B' T U : C} (cp : A ⟶ B) (cr : A' ⟶ B')
    (ip : A ⟶ T) (ir : A' ⟶ T) (irinv : T ⟶ A') (t : T ⟶ U)
    (kp : B ⟶ U) (kr : B' ⟶ U) (krinv : U ⟶ B')
    (cancelR : irinv ≫ ir = 𝟙 T) (cancelTensor : kr ≫ krinv = 𝟙 B')
    (compP : cp ≫ kp = ip ≫ t) (compR : cr ≫ kr = ir ≫ t) :
    (ip ≫ irinv) ≫ cr = cp ≫ (kp ≫ krinv) := by
  have recover : cr = (ir ≫ t) ≫ krinv := by
    rw [← compR, Category.assoc, cancelTensor, Category.comp_id]
  rw [recover]
  calc
    _ = ip ≫ (irinv ≫ ir) ≫ t ≫ krinv := by simp only [Category.assoc]
    _ = (ip ≫ t) ≫ krinv := by rw [cancelR]; simp only [Category.assoc, Category.id_comp]
    _ = _ := by rw [← compP]; simp only [Category.assoc]

/-- The forward underlying quasi-coherent composition comparison is the
actual module-sheaf comparison along the equal composite. -/
theorem module_composition_hom {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (eq : g ≫ f = q) (M : X.Modules) (hM : IsQuasiCoherentModule M) :
    ((quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
      (opCompositionProof f g q eq)).inv.toNatTrans.app ⟨M,hM⟩).hom =
      (Scheme.Modules.pullbackComp g f).hom.app M ≫ (Scheme.Modules.pullbackCongr eq).hom.app M := by
  subst q
  change (Scheme.Modules.pullbackComp g f).hom.app M =
    (Scheme.Modules.pullbackComp g f).hom.app M ≫ 𝟙 _
  exact (Category.comp_id _).symm

/-- The inverse underlying quasi-coherent composition comparison is the
inverse actual module-sheaf comparison along the equal composite. -/
theorem module_composition_inv {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (eq : g ≫ f = q) (M : X.Modules) (hM : IsQuasiCoherentModule M) :
    ((quasiCoherentModulesPseudofunctor.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
      (opCompositionProof f g q eq)).hom.toNatTrans.app ⟨M,hM⟩).hom =
      (Scheme.Modules.pullbackCongr eq).inv.app M ≫ (Scheme.Modules.pullbackComp g f).inv.app M := by
  subst q
  change (Scheme.Modules.pullbackComp g f).inv.app M =
    𝟙 _ ≫ (Scheme.Modules.pullbackComp g f).inv.app M
  exact (Category.id_comp _).symm

/-- The actual iterated module pullback comparison for an equal composite.
Its definition uses scheme-module pullback rather than full-subcategory data. -/
def moduleCompositionIso {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (eq : g ≫ f = q) (M : X.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M) ≅
      (Scheme.Modules.pullback q).obj M :=
  (Scheme.Modules.pullbackComp g f).app M ≪≫ (Scheme.Modules.pullbackCongr eq).app M

/-- Canonical module transitions agree with the actual scheme-module
composition isomorphisms, without changing the overlap maps. -/
theorem canonicalModuleTransition_eq_composition {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : X.Modules) (hM : IsQuasiCoherentModule M) (q : Y ⟶ X)
    {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover M hM q p r hp hr =
      (moduleCompositionIso (cover.f i) p q hp M).hom ≫
        (moduleCompositionIso (cover.f j) r q hr M).inv := by
  -- Each comparison reduces at its own composite base map.
  refine (canonicalModuleTransition_eq cover M hM q p r hp hr).trans
    (congrArg₂ (fun a b => a ≫ b) ?_ ?_)
  · subst hp
    exact module_composition_hom (cover.f i) p _ rfl M hM
  · subst hr
    exact module_composition_inv (cover.f j) r _ rfl M hM

/-- Finite tensor pullback respects the actual equal-composite comparison
on every carrier, including the unit for an empty input list. -/
theorem tensorModulesPullbackIso_composition
    {X Y Z : Scheme.{u}} {S : Type u} (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (eq : g ≫ f = q) (E : S → X.Modules)
    (hE : ∀ s, IsQuasiCoherentModule (E s)) (ss : List S) :
    (Scheme.Modules.pullback g).map (tensorModulesPullbackIso f E hE ss).hom ≫
      (tensorModulesPullbackIso g (fun s => (Scheme.Modules.pullback f).obj (E s))
        (fun s => (hE s).pullback) ss).hom ≫
      tensorModulesMap (fun s => (moduleCompositionIso f g q eq (E s)).hom) ss =
      (moduleCompositionIso f g q eq (tensorModules E ss)).hom ≫
        (tensorModulesPullbackIso q E hE ss).hom := by
  subst q
  simp only [moduleCompositionIso, Iso.trans_hom, Scheme.Modules.pullbackCongr,
    eqToIso_refl]
  exact tensorModulesPullbackIso_comp f g E hE ss

/-- The canonical overlap transition of the ordered tensor is the tensor
of the carrier transitions under the actual pullback comparisons. -/
theorem tensorModulesPullbackIso_canonicalTransition
    {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X) {S : Type u}
    (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s)) (ss : List S)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover (tensorModules E ss)
      (tensorModules_isQuasiCoherent E hE ss) q p r hp hr ≫
      (Scheme.Modules.pullback r).map (tensorModulesPullbackIso (cover.f j) E hE ss).hom ≫
      (tensorModulesPullbackIso r (fun s => (Scheme.Modules.pullback (cover.f j)).obj (E s))
        (fun s => (hE s).pullback) ss).hom =
    (Scheme.Modules.pullback p).map (tensorModulesPullbackIso (cover.f i) E hE ss).hom ≫
      (tensorModulesPullbackIso p (fun s => (Scheme.Modules.pullback (cover.f i)).obj (E s))
        (fun s => (hE s).pullback) ss).hom ≫
      tensorModulesMap (fun s => canonicalModuleTransition cover (E s) (hE s) q p r hp hr) ss := by
  let ip := moduleCompositionIso (cover.f i) p q hp (tensorModules E ss)
  let ir := moduleCompositionIso (cover.f j) r q hr (tensorModules E ss)
  let kp := fun s => moduleCompositionIso (cover.f i) p q hp (E s)
  let kr := fun s => moduleCompositionIso (cover.f j) r q hr (E s)
  let cp := (Scheme.Modules.pullback p).map
      (tensorModulesPullbackIso (cover.f i) E hE ss).hom ≫
    (tensorModulesPullbackIso p (fun s => (Scheme.Modules.pullback (cover.f i)).obj (E s))
      (fun s => (hE s).pullback) ss).hom
  let cr := (Scheme.Modules.pullback r).map
      (tensorModulesPullbackIso (cover.f j) E hE ss).hom ≫
    (tensorModulesPullbackIso r (fun s => (Scheme.Modules.pullback (cover.f j)).obj (E s))
      (fun s => (hE s).pullback) ss).hom
  have compP : cp ≫ (tensorModulesIso kp ss).hom =
      ip.hom ≫ (tensorModulesPullbackIso q E hE ss).hom :=
    tensorModulesPullbackIso_composition (cover.f i) p q hp E hE ss
  have compR : cr ≫ (tensorModulesIso kr ss).hom =
      ir.hom ≫ (tensorModulesPullbackIso q E hE ss).hom :=
    tensorModulesPullbackIso_composition (cover.f j) r q hr E hE ss
  have square := comparison_square cp cr ip.hom ir.hom ir.inv
    (tensorModulesPullbackIso q E hE ss).hom
    (tensorModulesIso kp ss).hom (tensorModulesIso kr ss).hom (tensorModulesIso kr ss).inv
    ir.inv_hom_id (tensorModulesIso kr ss).hom_inv_id compP compR
  have ht : canonicalModuleTransition cover (tensorModules E ss)
      (tensorModules_isQuasiCoherent E hE ss) q p r hp hr = ip.hom ≫ ir.inv :=
    canonicalModuleTransition_eq_composition cover _ _ q p r hp hr
  have hs : (fun s => canonicalModuleTransition cover (E s) (hE s) q p r hp hr) =
      (fun s => (kp s).hom ≫ (kr s).inv) :=
    funext fun s => canonicalModuleTransition_eq_composition cover _ _ q p r hp hr
  have square' : (ip.hom ≫ ir.inv) ≫ cr =
      cp ≫ tensorModulesMap (fun s => (kp s).hom ≫ (kr s).inv) ss :=
    square.trans (congrArg (fun m => cp ≫ m)
      (tensorModulesMap_comp (fun s => (kp s).hom) (fun s => (kr s).inv) ss)).symm
  change canonicalModuleTransition cover (tensorModules E ss)
    (tensorModules_isQuasiCoherent E hE ss) q p r hp hr ≫ cr =
    cp ≫ tensorModulesMap (fun s => canonicalModuleTransition cover (E s) (hE s) q p r hp hr) ss
  exact (congrArg (fun m => m ≫ cr) ht).trans
    (square'.trans (congrArg (fun m => cp ≫ tensorModulesMap m ss) hs).symm)

/-- The source tensor comparison obtained from actual carrier pullback
identifications. It retains the input order and the nullary unit. -/
def tensorCarrierPullbackIso {X Y : Scheme.{u}} {S : Type u} (f : Y ⟶ X)
    (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s)) (B : S → Y.Modules)
    (e : ∀ s, (Scheme.Modules.pullback f).obj (E s) ≅ B s) (ss : List S) :
    (Scheme.Modules.pullback f).obj (tensorModules E ss) ≅ tensorModules B ss :=
  tensorModulesPullbackIso f E hE ss ≪≫ tensorModulesIso e ss

/-- The source comparison's actual map is the canonical pullback map
followed by the tensor of the specified carrier identifications. -/
theorem tensorCarrierPullbackIso_hom {X Y : Scheme.{u}} {S : Type u} (f : Y ⟶ X)
    (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s)) (B : S → Y.Modules)
    (e : ∀ s, (Scheme.Modules.pullback f).obj (E s) ≅ B s) (ss : List S) :
    (tensorCarrierPullbackIso f E hE B e ss).hom =
      (tensorModulesPullbackIso f E hE ss).hom ≫ tensorModulesMap (fun s => (e s).hom) ss := rfl

/-- Pulling a source comparison to another test scheme gives the tensor
of the pulled carrier identifications under the canonical comparison. -/
theorem tensorCarrierPullbackIso_pullback {X Y Z : Scheme.{u}} {S : Type u}
    (f : Y ⟶ X) (p : Z ⟶ Y) (E : S → X.Modules)
    (hE : ∀ s, IsQuasiCoherentModule (E s)) (B : S → Y.Modules)
    (hB : ∀ s, IsQuasiCoherentModule (B s))
    (e : ∀ s, (Scheme.Modules.pullback f).obj (E s) ≅ B s) (ss : List S) :
    (Scheme.Modules.pullback p).map (tensorCarrierPullbackIso f E hE B e ss).hom ≫
      (tensorModulesPullbackIso p B hB ss).hom =
    ((Scheme.Modules.pullback p).map (tensorModulesPullbackIso f E hE ss).hom ≫
      (tensorModulesPullbackIso p (fun s => (Scheme.Modules.pullback f).obj (E s))
        (fun s => (hE s).pullback) ss).hom) ≫
      tensorModulesMap (fun s => (Scheme.Modules.pullback p).map (e s).hom) ss := by
  rw [tensorCarrierPullbackIso_hom, Functor.map_comp, Category.assoc,
    tensorModulesPullbackIso_naturality p (fun s => (hE s).pullback) hB]
  simp only [Category.assoc]

/-- Carrier identifications compatible with an overlap transition induce
compatible source tensor identifications, on every ordered input arity. -/
theorem tensorCarrierPullbackIso_transition
    {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X) {S : Type u}
    (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s)) (ss : List S)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    (B : S → (cover.X i).Modules) (C : S → (cover.X j).Modules)
    (hB : ∀ s, IsQuasiCoherentModule (B s)) (hC : ∀ s, IsQuasiCoherentModule (C s))
    (e : ∀ s, (Scheme.Modules.pullback (cover.f i)).obj (E s) ≅ B s)
    (g : ∀ s, (Scheme.Modules.pullback (cover.f j)).obj (E s) ≅ C s)
    (d : ∀ s, (Scheme.Modules.pullback p).obj (B s) ⟶ (Scheme.Modules.pullback r).obj (C s))
    (comm : ∀ s, (Scheme.Modules.pullback p).map (e s).hom ≫ d s =
      canonicalModuleTransition cover (E s) (hE s) q p r hp hr ≫
        (Scheme.Modules.pullback r).map (g s).hom) :
    canonicalModuleTransition cover (tensorModules E ss)
        (tensorModules_isQuasiCoherent E hE ss) q p r hp hr ≫
      ((Scheme.Modules.pullback r).map (tensorCarrierPullbackIso (cover.f j) E hE C g ss).hom ≫
        (tensorModulesPullbackIso r C hC ss).hom) =
    ((Scheme.Modules.pullback p).map (tensorCarrierPullbackIso (cover.f i) E hE B e ss).hom ≫
      (tensorModulesPullbackIso p B hB ss).hom) ≫ tensorModulesMap d ss := by
  rw [tensorCarrierPullbackIso_pullback, tensorCarrierPullbackIso_pullback]
  let cp := (Scheme.Modules.pullback p).map (tensorModulesPullbackIso (cover.f i) E hE ss).hom ≫
    (tensorModulesPullbackIso p (fun s => (Scheme.Modules.pullback (cover.f i)).obj (E s))
      (fun s => (hE s).pullback) ss).hom
  let cr := (Scheme.Modules.pullback r).map (tensorModulesPullbackIso (cover.f j) E hE ss).hom ≫
    (tensorModulesPullbackIso r (fun s => (Scheme.Modules.pullback (cover.f j)).obj (E s))
      (fun s => (hE s).pullback) ss).hom
  let dp := fun s => (Scheme.Modules.pullback p).map (e s).hom
  let dr := fun s => (Scheme.Modules.pullback r).map (g s).hom
  let dt := fun s => canonicalModuleTransition cover (E s) (hE s) q p r hp hr
  have canonical : canonicalModuleTransition cover (tensorModules E ss)
      (tensorModules_isQuasiCoherent E hE ss) q p r hp hr ≫ cr =
      cp ≫ tensorModulesMap dt ss :=
    tensorModulesPullbackIso_canonicalTransition cover E hE ss q p r hp hr
  have input : tensorModulesMap dp ss ≫ tensorModulesMap d ss =
      tensorModulesMap dt ss ≫ tensorModulesMap dr ss := by
    rw [← tensorModulesMap_comp, ← tensorModulesMap_comp]
    exact congrArg (fun m => tensorModulesMap m ss) (funext comm)
  change canonicalModuleTransition cover (tensorModules E ss)
      (tensorModules_isQuasiCoherent E hE ss) q p r hp hr ≫ (cr ≫ tensorModulesMap dr ss) =
      (cp ≫ tensorModulesMap dp ss) ≫ tensorModulesMap d ss
  calc
    _ = (canonicalModuleTransition cover (tensorModules E ss)
        (tensorModules_isQuasiCoherent E hE ss) q p r hp hr ≫ cr) ≫ tensorModulesMap dr ss :=
      (Category.assoc _ _ _).symm
    _ = (cp ≫ tensorModulesMap dt ss) ≫ tensorModulesMap dr ss :=
      congrArg (fun m => m ≫ tensorModulesMap dr ss) canonical
    _ = cp ≫ (tensorModulesMap dp ss ≫ tensorModulesMap d ss) := by
      rw [Category.assoc, ← input]
    _ = _ := (Category.assoc _ _ _).symm

/-- Carrier and tensor comparison squares transport an operation-preserving square. -/
private theorem conjugated_operation_square {C : Type (u+1)} [Category.{u} C]
    {A A' B B' T T' V V' W W' : C}
    (a : A ⟶ B) (b : A' ⟶ B') (up : B ≅ T) (ur : B' ≅ T')
    (ep : V ≅ W) (er : V' ≅ W') (op : B ⟶ W) (oq : B' ⟶ W')
    (source : A ⟶ A') (target : V ⟶ V') (ds : T ⟶ T') (d : W ⟶ W')
    (sourceComm : source ≫ (b ≫ ur.hom) = (a ≫ up.hom) ≫ ds)
    (operationComm : up.inv ≫ op ≫ d = ds ≫ ur.inv ≫ oq)
    (carrierComm : ep.hom ≫ d = target ≫ er.hom) :
    (a ≫ op ≫ ep.inv) ≫ target = source ≫ (b ≫ oq ≫ er.inv) := by
  apply (cancel_mono er.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← carrierComm, Iso.inv_hom_id_assoc]
  have preserves : op ≫ d = up.hom ≫ ds ≫ ur.inv ≫ oq := by
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun m => up.hom ≫ m) operationComm
  calc
    _ = (a ≫ up.hom) ≫ ds ≫ ur.inv ≫ oq := by rw [preserves]; simp only [Category.assoc]
    _ = (source ≫ (b ≫ ur.hom)) ≫ ur.inv ≫ oq := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ ur.inv ≫ oq) sourceComm.symm
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Transport a local primitive operation through its actual carrier
pullback identifications. This is a module map from the global tensor source. -/
def conjugatedLocalOperation {X Y : Scheme.{u}} {S : Type u} (f : Y ⟶ X)
    (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s)) (B : S → Y.Modules)
    (e : ∀ s, (Scheme.Modules.pullback f).obj (E s) ≅ B s)
    (ss : List S) (out : S) (a : tensorModules B ss ⟶ B out) :
    (Scheme.Modules.pullback f).obj (tensorModules E ss) ⟶
      (Scheme.Modules.pullback f).obj (E out) :=
  (tensorCarrierPullbackIso f E hE B e ss).hom ≫ a ≫ (e out).inv

/-- Actual overlap preservation of a primitive operation implies
compatibility of its conjugated module maps in the canonical descent data. -/
theorem conjugatedLocalOperation_comm
    {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X) {S : Type u}
    (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s)) (ss : List S) (out : S)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q)
    (B : S → (cover.X i).Modules) (C : S → (cover.X j).Modules)
    (hB : ∀ s, IsQuasiCoherentModule (B s)) (hC : ∀ s, IsQuasiCoherentModule (C s))
    (e : ∀ s, (Scheme.Modules.pullback (cover.f i)).obj (E s) ≅ B s)
    (g : ∀ s, (Scheme.Modules.pullback (cover.f j)).obj (E s) ≅ C s)
    (d : ∀ s, (Scheme.Modules.pullback p).obj (B s) ⟶ (Scheme.Modules.pullback r).obj (C s))
    (comm : ∀ s, (Scheme.Modules.pullback p).map (e s).hom ≫ d s =
      canonicalModuleTransition cover (E s) (hE s) q p r hp hr ≫
        (Scheme.Modules.pullback r).map (g s).hom)
    (a : tensorModules B ss ⟶ B out) (b : tensorModules C ss ⟶ C out)
    (preserves : (tensorModulesPullbackIso p B hB ss).inv ≫ (Scheme.Modules.pullback p).map a ≫ d out =
      tensorModulesMap d ss ≫ (tensorModulesPullbackIso r C hC ss).inv ≫
        (Scheme.Modules.pullback r).map b) :
    (Scheme.Modules.pullback p).map (conjugatedLocalOperation (cover.f i) E hE B e ss out a) ≫
      canonicalModuleTransition cover (E out) (hE out) q p r hp hr =
    canonicalModuleTransition cover (tensorModules E ss)
        (tensorModules_isQuasiCoherent E hE ss) q p r hp hr ≫
      (Scheme.Modules.pullback r).map (conjugatedLocalOperation (cover.f j) E hE C g ss out b) := by
  have sourceComm := tensorCarrierPullbackIso_transition cover E hE ss q p r hp hr B C hB hC e g d comm
  have square := conjugated_operation_square
    ((Scheme.Modules.pullback p).map (tensorCarrierPullbackIso (cover.f i) E hE B e ss).hom)
    ((Scheme.Modules.pullback r).map (tensorCarrierPullbackIso (cover.f j) E hE C g ss).hom)
    (tensorModulesPullbackIso p B hB ss) (tensorModulesPullbackIso r C hC ss)
    ((Scheme.Modules.pullback p).mapIso (e out)) ((Scheme.Modules.pullback r).mapIso (g out))
    ((Scheme.Modules.pullback p).map a) ((Scheme.Modules.pullback r).map b)
    (canonicalModuleTransition cover (tensorModules E ss) (tensorModules_isQuasiCoherent E hE ss) q p r hp hr)
    (canonicalModuleTransition cover (E out) (hE out) q p r hp hr)
    (tensorModulesMap d ss) (d out) sourceComm preserves (comm out)
  simpa only [conjugatedLocalOperation, Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv] using square

/-- Quasi-coherent pullback acts by the actual module-sheaf map. -/
private theorem qcPullback_map_hom {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : quasiCoherentModulesPseudofunctor.obj (.mk (op X))} (a : M ⟶ N) :
    (((quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.map a).hom) =
      (Scheme.Modules.pullback f).map a.hom := rfl

/-- Only the written proof of an overlap composite changes in this transition equality. -/
private theorem moduleDescent_hom_proofs {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (D : FppfModuleDescentData cover)
    (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp hp' : p ≫ cover.f i = q) (hr hr' : r ≫ cover.f j = q) :
    D.hom q p r hp hr = D.hom q p r hp' hr' :=
  congrArg₂ (fun a b => D.hom q p r a b) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Build an actual descent arrow from compatible underlying maps, with the descent objects abstract. -/
private def quasiCoherentDescentMap {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D E : FppfModuleDescentData cover)
    (m : ∀ i, (D.obj i).obj ⟶ (E.obj i).obj)
    (comm : ∀ (Y : Scheme.{u}) (q : Y ⟶ X) (i j : cover.I₀)
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (m i) ≫ (E.hom q p r hp hr).hom =
        (D.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (m j)) : D ⟶ E where
  hom i := ObjectProperty.homMk (m i)
  comm Y q i j p r hp hr := by
    apply ObjectProperty.hom_ext
    rw [@ObjectProperty.FullSubcategory.comp_hom Y.Modules _ (fun M => IsQuasiCoherentModule M),
      @ObjectProperty.FullSubcategory.comp_hom Y.Modules _ (fun M => IsQuasiCoherentModule M)]
    rw [qcPullback_map_hom p, qcPullback_map_hom r]
    rw [moduleDescent_hom_proofs cover E q (i := i) (j := j) p r _ hp _ hr,
      moduleDescent_hom_proofs cover D q (i := i) (j := j) p r _ hp _ hr]
    exact comm Y q i j p r hp hr

/-- The named transition agrees with the comparison on the same written carrier object. -/
private theorem canonicalModuleTransition_asComparison {X Y : Scheme.{u}}
    (cover : FppfCover.{u,v} X) (M : X.Modules) (hM : IsQuasiCoherentModule M) (q : Y ⟶ X)
    {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    canonicalModuleTransition cover M hM q p r hp hr =
      (((fppfModuleComparison cover).obj ⟨M,hM⟩).hom q p r hp hr).hom := by
  dsimp only [canonicalModuleTransition]

/-- Transport the two transition arrows in a module-map compatibility square. -/
private theorem middle_square {C : Type (u+1)} [Category.{u} C]
    {A B D E : C} (a : A ⟶ B) (d : D ⟶ E) {b b' : B ⟶ E} {c c' : A ⟶ D}
    (hb : b = b') (hc : c = c') (h : a ≫ b = c ≫ d) : a ≫ b' = c' ≫ d :=
  (congrArg (fun f => a ≫ f) hb).symm.trans
    (h.trans (congrArg (fun f => f ≫ d) hc))

/-- Recovery by the actual comparison implies recovery on every original cover component. -/
private theorem comparison_component_recovery
    (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1})
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {M N : F.obj (.mk (op X))}
    (a : M ⟶ N) (lifted : (F.toDescentData cover.f).obj M ⟶ (F.toDescentData cover.f).obj N)
    (recovers : (F.toDescentData cover.f).map a = lifted) (i : cover.I₀) :
    (F.map (cover.f i).op.toLoc).toFunctor.map a = lifted.hom i :=
  congrArg (fun f => f.hom i) recovers

/-- The constructed descent arrow retains each original local module map. -/
private theorem quasiCoherentDescentMap_hom {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (D E : FppfModuleDescentData cover)
    (m : ∀ i, (D.obj i).obj ⟶ (E.obj i).obj)
    (comm : ∀ (Y : Scheme.{u}) (q : Y ⟶ X) (i j : cover.I₀)
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (m i) ≫ (E.hom q p r hp hr).hom =
        (D.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (m j)) (i : cover.I₀) :
    ((quasiCoherentDescentMap cover D E m comm).hom i).hom = m i := rfl

/-- Actual compatible module maps on an fppf family have a global
map between the specified quasi-coherent sheaves. This is the full-faithfulness
API used to descend every primitive operation's tensor source. -/
theorem exists_moduleMap_of_fppf_compatible
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {M N : X.Modules}
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (m : ∀ i, (Scheme.Modules.pullback (cover.f i)).obj M ⟶
      (Scheme.Modules.pullback (cover.f i)).obj N)
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (m i) ≫ canonicalModuleTransition cover N hN q p r hp hr =
        canonicalModuleTransition cover M hM q p r hp hr ≫ (Scheme.Modules.pullback r).map (m j)) :
    ∃ a : M ⟶ N, ∀ i, (Scheme.Modules.pullback (cover.f i)).map a = m i := by
  have compatible : ∀ (Y : Scheme.{u}) (q : Y ⟶ X) (i j : cover.I₀)
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (m i) ≫
          (((fppfModuleComparison cover).obj ⟨N,hN⟩).hom q p r hp hr).hom =
        (((fppfModuleComparison cover).obj ⟨M,hM⟩).hom q p r hp hr).hom ≫
          (Scheme.Modules.pullback r).map (m j) := by
    intro Y q i j p r hp hr
    exact middle_square ((Scheme.Modules.pullback p).map (m i))
      ((Scheme.Modules.pullback r).map (m j))
      (canonicalModuleTransition_asComparison cover N hN q p r hp hr)
      (canonicalModuleTransition_asComparison cover M hM q p r hp hr)
      (comm (Y := Y) (i := i) (j := j) q p r hp hr)
  let lifted := quasiCoherentDescentMap cover
    ((fppfModuleComparison cover).obj ⟨M,hM⟩) ((fppfModuleComparison cover).obj ⟨N,hN⟩) m compatible
  obtain ⟨a, recovers, _⟩ := fppfModuleComparison_existsUnique cover lifted
  refine ⟨a.hom, fun i => ?_⟩
  have hc := comparison_component_recovery quasiCoherentModulesPseudofunctor cover a lifted recovers i
  exact (qcPullback_map_hom (cover.f i) a).symm.trans
    ((congrArg (fun f => f.hom) hc).trans (quasiCoherentDescentMap_hom cover
      ((fppfModuleComparison cover).obj ⟨M,hM⟩) ((fppfModuleComparison cover).obj ⟨N,hN⟩) m compatible i))

/-- Lemma 6.2 operation API: actual compatible carrier identifications
and preservation of a local primitive operation produce its global module
map. The resulting equation is exactly preservation by the local carrier
isomorphisms, for arbitrary finite ordered arities including zero. -/
theorem exists_operation_of_fppf_carrier_isomorphisms
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) {S : Type u}
    (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s))
    (B : ∀ i, S → (cover.X i).Modules) (hB : ∀ i s, IsQuasiCoherentModule (B i s))
    (e : ∀ i s, (Scheme.Modules.pullback (cover.f i)).obj (E s) ≅ B i s)
    (ss : List S) (out : S) (a : ∀ i, tensorModules (B i) ss ⟶ B i out)
    (d : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (_hp : p ≫ cover.f i = q) (_hr : r ≫ cover.f j = q),
      ∀ s, (Scheme.Modules.pullback p).obj (B i s) ⟶ (Scheme.Modules.pullback r).obj (B j s))
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (s : S),
      (Scheme.Modules.pullback p).map (e i s).hom ≫ d q p r hp hr s =
      canonicalModuleTransition cover (E s) (hE s) q p r hp hr ≫
        (Scheme.Modules.pullback r).map (e j s).hom)
    (preserves : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (tensorModulesPullbackIso p (B i) (hB i) ss).inv ≫
        (Scheme.Modules.pullback p).map (a i) ≫ d q p r hp hr out =
      tensorModulesMap (d q p r hp hr) ss ≫
        (tensorModulesPullbackIso r (B j) (hB j) ss).inv ≫
        (Scheme.Modules.pullback r).map (a j)) :
    ∃ global : tensorModules E ss ⟶ E out, ∀ i,
      ((tensorModulesPullbackIso (cover.f i) E hE ss).inv ≫
        (Scheme.Modules.pullback (cover.f i)).map global) ≫ (e i out).hom =
      tensorModulesMap (fun s => (e i s).hom) ss ≫ a i := by
  obtain ⟨global, recovers⟩ := exists_moduleMap_of_fppf_compatible cover
    (tensorModules_isQuasiCoherent E hE ss) (hE out)
    (fun i => conjugatedLocalOperation (cover.f i) E hE (B i) (e i) ss out (a i))
    (fun {Y} q {i j} p r hp hr => conjugatedLocalOperation_comm cover E hE ss out q p r hp hr
      _ _ (hB _) (hB _) (e _) (e _) (d q p r hp hr)
      (comm q p r hp hr) _ _ (preserves q p r hp hr))
  refine ⟨global, fun i => ?_⟩
  rw [recovers i]
  simp only [conjugatedLocalOperation, tensorCarrierPullbackIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end
end SHIGURE.RealizationFamilies
