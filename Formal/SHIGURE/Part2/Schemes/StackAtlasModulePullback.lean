import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleComparisons

/-! # Pullback of original modules descended from an atlas action -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u
/-- The pseudofunctor of quasi-coherent modules and native scheme pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Base change on any ordinary covering family with explicit refinement
maps. Only the cover, scheme maps and their commuting equations are inputs. -/
def baseChangeAlong (s : StackAtlasLocalLifts F x T) {Y : Scheme.{u}} (f : Y ⟶ T.base)
    (C : FppfCover.{u,u} Y) (α : C.I₀ → s.cover.I₀)
    (g : ∀ i, C.X i ⟶ s.cover.X (α i))
    (w : ∀ i, g i ≫ s.cover.f (α i) = C.f i ≫ f) :
    StackAtlasLocalLifts F x (CoGrothendieck.domainCartesianLift T.fiber f) where
  cover := C
  leg i := g i ≫ s.leg (α i)
  comparison i :=
    stackAtlasPullIso (s.comparison (α i)) (g i) (g i ≫ s.leg (α i)) (C.f i ≫ f) rfl (w i) ≪≫
      (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc (C.f i).op.toLoc (C.f i ≫ f).op.toLoc)).app T.fiber

/-- Arbitrary scheme pullback of the actual cover, atlas maps and original
structural comparisons. This construction never recomputes an image ideal. -/
def pullback (s : StackAtlasLocalLifts F x T) {Y : Scheme.{u}} (f : Y ⟶ T.base) :
    StackAtlasLocalLifts F x (CoGrothendieck.domainCartesianLift T.fiber f) :=
  s.baseChangeAlong f (s.cover.pullback₁ f) id (fun i => s.cover.pullbackHom f i) (fun i => s.cover.pullbackHom_map f i)

/-- An actual vertical structural isomorphism changes only the original
comparison with the test point; the source atlas module is retained. -/
def transport (s : StackAtlasLocalLifts F x T)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t) :
    StackAtlasLocalLifts F x (⟨T.base, t⟩ : CoGrothendieck F) where
  cover := s.cover
  leg := s.leg
  comparison i := s.comparison i ≪≫ (F.map (s.cover.f i).op.toLoc).toFunctor.mapIso e

end StackAtlasLocalLifts
/-- Pulling a mapped arrow with the composition constraints equals mapping it along the identified composite. -/
private theorem atlasPullHom_mapped {P : StackGeometry.SchemePF.{u}}
    {X Y Z : Scheme.{u}} {M N : P.obj (.mk (op X))} (m : M ⟶ N)
    (j : Y ⟶ X) (k : Z ⟶ Y) (q : Z ⟶ X) (eq : k ≫ j = q) :
    pullHom ((P.map j.op.toLoc).toFunctor.map m) k q q eq eq =
      (P.map q.op.toLoc).toFunctor.map m := by
  let c := P.mapComp' j.op.toLoc k.op.toLoc q.op.toLoc (congrArg (fun z => z.op.toLoc) eq)
  have h : (P.map q.op.toLoc).toFunctor.map m ≫ c.hom.toNatTrans.app N =
      c.hom.toNatTrans.app M ≫ (P.map k.op.toLoc).toFunctor.map
        ((P.map j.op.toLoc).toFunctor.map m) := c.hom.toNatTrans.naturality m
  change c.hom.toNatTrans.app M ≫ _ ≫ c.inv.toNatTrans.app N = _
  rw [← Category.assoc, ← h, Category.assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Changing the structural point by its genuine vertical isomorphism
leaves the original atlas-overlap arrow unchanged. -/
theorem transport_structuralHom (s : StackAtlasLocalLifts F x T)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) {i j : s.cover.I₀}
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) :
    (s.transport e).structuralHom q a b ha hb = s.structuralHom q a b ha hb := by
  dsimp only [structuralHom, stackAtlasPullIso, transport, Iso.trans_hom, Iso.trans_inv,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv]
  rw [stackAtlasPullHom_comp _ _ a (a ≫ s.leg i) q q rfl ha ha,
    stackAtlasPullHom_comp _ _ b q q (b ≫ s.leg j) hb hb rfl,
    atlasPullHom_mapped e.hom (s.cover.f i) a q ha,
    atlasPullHom_mapped e.inv (s.cover.f j) b q hb]
  simp only [Category.assoc]
  rw [← Category.assoc ((F.map q.op.toLoc).toFunctor.map e.hom),
    ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Transport of the original test point preserves every original source
component and overlap map; the comparison is identity on its components. -/
def transportDataIso (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t) :
    s.moduleDescentData A ≅ (s.transport e).moduleDescentData A :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [s.moduleDescentData_hom A q a b ha hb,
      (s.transport e).moduleDescentData_hom A q a b ha hb, transport_structuralHom]
    rfl)

/-- Effective descent transports the full original module along an actual
vertical structure isomorphism. -/
def descendedTransportIso (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t) :
    s.descendedModule A ≅ (s.transport e).descendedModule A :=
  (fppfModuleComparison_fullyFaithful s.cover).preimageIso
    (s.descendedModuleComparison A ≪≫ s.transportDataIso A e ≪≫
      ((s.transport e).descendedModuleComparison A).symm)

end StackAtlasLocalLifts

/-- Pulling a pseudofunctor composition constraint gives the constraint for the identified composite test. -/
private theorem atlasPullHom_compConstraint {P : StackGeometry.SchemePF.{u}}
    {T Y V W : Scheme.{u}} (f : Y ⟶ T) (k : V ⟶ Y) (a : W ⟶ V)
    (q : W ⟶ Y) (ha : a ≫ k = q) (M : P.obj (.mk (op T))) :
    pullHom ((P.mapComp' f.op.toLoc k.op.toLoc (k ≫ f).op.toLoc).hom.toNatTrans.app M)
        a (q ≫ f) q (by rw [← Category.assoc, ha]) ha =
      (P.mapComp' f.op.toLoc q.op.toLoc (q ≫ f).op.toLoc).hom.toNatTrans.app M := by
  exact (P.mapComp'₀₁₃_hom_app f.op.toLoc k.op.toLoc a.op.toLoc
    (k ≫ f).op.toLoc q.op.toLoc (q ≫ f).op.toLoc rfl
    (congrArg (fun r => r.op.toLoc) ha) rfl M).symm

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Read an original structural comparison at a test with any explicitly
identified composite atlas map. -/
def comparisonOnTest (s : StackAtlasLocalLifts F x T) {Y : Scheme.{u}}
    (q : Y ⟶ T.base) (i : s.cover.I₀) (a : Y ⟶ s.cover.X i)
    (ha : a ≫ s.cover.f i = q) (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (F.map r.op.toLoc).toFunctor.obj x ≅ (F.map q.op.toLoc).toFunctor.obj T.fiber :=
  stackAtlasPullIso (s.comparison i) a r q hr ha

/-- Compare two atlas lifts using explicitly identified composite atlas maps and the common test structure. -/
private def structuralHomAt (s : StackAtlasLocalLifts F x T) {Y : Scheme.{u}}
    (q : Y ⟶ T.base) {i j : s.cover.I₀}
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q)
    (r t : Y ⟶ X) (hr : a ≫ s.leg i = r) (ht : b ≫ s.leg j = t) :
    (F.map r.op.toLoc).toFunctor.obj x ⟶ (F.map t.op.toLoc).toFunctor.obj x :=
  (s.comparisonOnTest q i a ha r hr).hom ≫ (s.comparisonOnTest q j b hb t ht).inv

/-- Express a descent overlap map using the action on the explicitly identified composite atlas maps. -/
private theorem moduleDescentData_homAt (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q)
    (r t : Y ⟶ X) (hr : a ≫ s.leg i = r) (ht : b ≫ s.leg j = t) :
    (s.moduleDescentData A).hom q a b ha hb =
      (Q.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
        (congrArg (fun k => k.op.toLoc) hr)).inv.toNatTrans.app A.module ≫
      A.hom r t (s.structuralHomAt q a b ha hb r t hr ht) ≫
      (Q.mapComp' (s.leg j).op.toLoc b.op.toLoc t.op.toLoc
        (congrArg (fun k => k.op.toLoc) ht)).hom.toNatTrans.app A.module := by
  subst r
  subst t
  exact s.moduleDescentData_hom A q a b ha hb

/-- Native pullback of the original structural comparison on an arbitrary
ordinary refinement of the atlas-lifting cover. -/
theorem baseChangeAlong_comparisonOnTest (s : StackAtlasLocalLifts F x T)
    {Y Z : Scheme.{u}} (f : Y ⟶ T.base) (C : FppfCover.{u,u} Y) (α : C.I₀ → s.cover.I₀)
    (g : ∀ i, C.X i ⟶ s.cover.X (α i)) (w : ∀ i, g i ≫ s.cover.f (α i) = C.f i ≫ f)
    (q : Z ⟶ Y) (i : C.I₀) (a : Z ⟶ C.X i) (ha : a ≫ C.f i = q)
    (r : Z ⟶ X) (hr : a ≫ (g i ≫ s.leg (α i)) = r) :
    (s.baseChangeAlong f C α g w).comparisonOnTest q i a ha r hr =
      s.comparisonOnTest (q ≫ f) (α i) (a ≫ g i)
        (by rw [Category.assoc, w i, ← Category.assoc, ha]) r ((Category.assoc _ _ _).trans hr) ≪≫
        (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc q.op.toLoc (q ≫ f).op.toLoc)).app T.fiber := by
  apply Iso.ext
  change pullHom
    (pullHom (s.comparison (α i)).hom (g i) (g i ≫ s.leg (α i)) (C.f i ≫ f) rfl (w i) ≫
      (F.mapComp' f.op.toLoc (C.f i).op.toLoc (C.f i ≫ f).op.toLoc).hom.toNatTrans.app T.fiber)
      a r q hr ha = _
  rw [stackAtlasPullHom_comp _ _ a r (q ≫ f) q hr
    (by rw [← Category.assoc, ha]) ha, pullHom_pullHom]
  rw [atlasPullHom_compConstraint f (C.f i) a q ha T.fiber]
  rfl

/-- Pulling back the actual atlas-lift comparison agrees with the original
comparison and the native pseudofunctor composition constraint. -/
theorem pullback_comparisonOnTest (s : StackAtlasLocalLifts F x T)
    {Y Z : Scheme.{u}} (f : Y ⟶ T.base) (q : Z ⟶ Y) (i : s.cover.I₀)
    (a : Z ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q)
    (r : Z ⟶ X) (hr : a ≫ (s.cover.pullbackHom f i ≫ s.leg i) = r) :
    (s.pullback f).comparisonOnTest q i a ha r hr =
      s.comparisonOnTest (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f i, ← Category.assoc, ha])
        r ((Category.assoc _ _ _).trans hr) ≪≫
        (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc q.op.toLoc (q ≫ f).op.toLoc)).app T.fiber :=
  s.baseChangeAlong_comparisonOnTest f (s.cover.pullback₁ f) id (fun i => s.cover.pullbackHom f i)
    (fun i => s.cover.pullbackHom_map f i) q i a ha r hr

end StackAtlasLocalLifts

/-- The two composition-constraint routes from a triple composite pullback to iterated pullback coincide. -/
private theorem atlasCompAssocIso {P : StackGeometry.SchemePF.{u}}
    {X Y Z W : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z)
    (M : P.obj (.mk (op X))) :
    (Cat.Hom.toNatIso (P.mapComp' (g ≫ f).op.toLoc h.op.toLoc ((h ≫ g) ≫ f).op.toLoc
      (congrArg (fun r => r.op.toLoc) (Category.assoc h g f).symm))).app M ≪≫
        (P.map h.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (P.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc)).app M) =
      (Cat.Hom.toNatIso (P.mapComp' f.op.toLoc (h ≫ g).op.toLoc ((h ≫ g) ≫ f).op.toLoc)).app M ≪≫
        (Cat.Hom.toNatIso (P.mapComp' g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc)).app
          ((P.map f.op.toLoc).toFunctor.obj M) := by
  apply Iso.ext
  apply (cancel_mono ((Cat.Hom.toNatIso (P.mapComp' g.op.toLoc h.op.toLoc
    (h ≫ g).op.toLoc)).app ((P.map f.op.toLoc).toFunctor.obj M)).inv).1
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact atlasPullHom_compConstraint f g h (h ≫ g) rfl M

/-- Transporting an arrow through two equal isomorphism factorizations gives the same comparison after cancellation. -/
private theorem atlasFlattenSquare {C : Type*} [Category C]
    {A B C₀ D A' B' C' D' : C} (a : A ≅ B) (g : B ≅ C₀) (b : A ≅ D) (h : D ≅ C₀)
    (a' : A' ≅ B') (g' : B' ≅ C') (b' : A' ≅ D') (h' : D' ≅ C')
    (m : A ⟶ A') (left : b ≪≫ h = a ≪≫ g) (right : b' ≪≫ h' = a' ≪≫ g') :
    h.inv ≫ (b.inv ≫ m ≫ b'.hom) =
      (g.inv ≫ (a.inv ≫ m ≫ a'.hom) ≫ g'.hom) ≫ h'.inv := by
  have hf := congrArg Iso.inv left
  simp only [Iso.trans_inv] at hf
  have hb := congrArg Iso.hom right
  simp only [Iso.trans_hom] at hb
  have hb' : a'.hom ≫ g'.hom ≫ h'.inv = b'.hom := by
    rw [← Category.assoc, ← hb, Category.assoc, h'.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [← Category.assoc h.inv b.inv, hf]
  simp only [Category.assoc]
  rw [hb']

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The structural arrow for refined base-changed lifts is the original arrow on the composite test. -/
private theorem baseChangeAlong_structuralHomAt (s : StackAtlasLocalLifts F x T)
    {Y W : Scheme.{u}} (f : Y ⟶ T.base) (C : FppfCover.{u,u} Y) (α : C.I₀ → s.cover.I₀)
    (g : ∀ i, C.X i ⟶ s.cover.X (α i)) (w : ∀ i, g i ≫ s.cover.f (α i) = C.f i ≫ f)
    (q : W ⟶ Y) {i j : C.I₀} (a : W ⟶ C.X i) (b : W ⟶ C.X j)
    (ha : a ≫ C.f i = q) (hb : b ≫ C.f j = q) :
    (s.baseChangeAlong f C α g w).structuralHomAt q a b ha hb
        ((a ≫ g i) ≫ s.leg (α i)) ((b ≫ g j) ≫ s.leg (α j))
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm =
      s.structuralHom (q ≫ f) (a ≫ g i) (b ≫ g j)
        (by rw [Category.assoc, w i, ← Category.assoc, ha])
        (by rw [Category.assoc, w j, ← Category.assoc, hb]) := by
  dsimp only [structuralHomAt]
  rw [s.baseChangeAlong_comparisonOnTest f C α g w q i a ha _ (Category.assoc _ _ _).symm,
    s.baseChangeAlong_comparisonOnTest f C α g w q j b hb _ (Category.assoc _ _ _).symm]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Refinement and arbitrary base change of the original source datum are
compared using only native pullback composition of the original atlas module. -/
def baseChangeDataIso (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (f : Y ⟶ T.base) (C : FppfCover.{u,u} Y) (α : C.I₀ → s.cover.I₀)
    (g : ∀ i, C.X i ⟶ s.cover.X (α i)) (w : ∀ i, g i ≫ s.cover.f (α i) = C.f i ≫ f) :
    (Pseudofunctor.DescentData.pullFunctor Q (f := s.cover.f) (p := f) (f' := C.f)
      (α := α) (p' := g) w).obj (s.moduleDescentData A) ≅
        (s.baseChangeAlong f C α g w).moduleDescentData A :=
  Pseudofunctor.DescentData.isoMk
    (fun i => ((Cat.Hom.toNatIso (Q.mapComp' (s.leg (α i)).op.toLoc
      (g i).op.toLoc (g i ≫ s.leg (α i)).op.toLoc)).app A.module).symm) (by
    intro W q i j a b ha hb
    cases ha
    let q : W ⟶ Y := a ≫ C.f i
    have ha : a ≫ C.f i = q := rfl
    let r := (a ≫ g i) ≫ s.leg (α i)
    let t := (b ≫ g j) ≫ s.leg (α j)
    have hai : (a ≫ g i) ≫ s.cover.f (α i) = q ≫ f := by
      rw [Category.assoc, w i, ← Category.assoc, ha]
    have hbj : (b ≫ g j) ≫ s.cover.f (α j) = q ≫ f := by
      rw [Category.assoc, w j, ← Category.assoc, hb]
    dsimp only [Pseudofunctor.DescentData.pullFunctor_obj, Pseudofunctor.DescentData.pullFunctorObj_hom]
    rw [(s.baseChangeAlong f C α g w).moduleDescentData_homAt A q a b ha hb r t
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm,
      Pseudofunctor.DescentData.pullFunctorObjHom_eq w (s.moduleDescentData A)
        q a b (q ≫ f) (a ≫ g i) (b ≫ g j) ha hb rfl rfl rfl,
      s.moduleDescentData_hom A (q ≫ f) (a ≫ g i) (b ≫ g j) hai hbj,
      baseChangeAlong_structuralHomAt]
    let ai := (Cat.Hom.toNatIso (Q.mapComp' (s.leg (α i)).op.toLoc
      (a ≫ g i).op.toLoc r.op.toLoc)).app A.module
    let gi := (Cat.Hom.toNatIso (Q.mapComp' (g i).op.toLoc a.op.toLoc
      (a ≫ g i).op.toLoc)).app ((Q.map (s.leg (α i)).op.toLoc).toFunctor.obj A.module)
    let bi := (Cat.Hom.toNatIso (Q.mapComp' (g i ≫ s.leg (α i)).op.toLoc a.op.toLoc
      r.op.toLoc (congrArg (fun k : W ⟶ X => k.op.toLoc)
        (Category.assoc a (g i) (s.leg (α i))).symm))).app A.module
    let hi := (Q.map a.op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (Q.mapComp' (s.leg (α i)).op.toLoc (g i).op.toLoc
        (g i ≫ s.leg (α i)).op.toLoc)).app A.module)
    let aj := (Cat.Hom.toNatIso (Q.mapComp' (s.leg (α j)).op.toLoc
      (b ≫ g j).op.toLoc t.op.toLoc)).app A.module
    let gj := (Cat.Hom.toNatIso (Q.mapComp' (g j).op.toLoc b.op.toLoc
      (b ≫ g j).op.toLoc)).app ((Q.map (s.leg (α j)).op.toLoc).toFunctor.obj A.module)
    let bj := (Cat.Hom.toNatIso (Q.mapComp' (g j ≫ s.leg (α j)).op.toLoc b.op.toLoc
      t.op.toLoc (congrArg (fun k : W ⟶ X => k.op.toLoc)
        (Category.assoc b (g j) (s.leg (α j))).symm))).app A.module
    let hj := (Q.map b.op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (Q.mapComp' (s.leg (α j)).op.toLoc (g j).op.toLoc
        (g j ≫ s.leg (α j)).op.toLoc)).app A.module)
    change hi.inv ≫ (bi.inv ≫ A.hom r t (s.structuralHom (q ≫ f) (a ≫ g i) (b ≫ g j) hai hbj) ≫ bj.hom) =
      (gi.inv ≫ (ai.inv ≫ A.hom r t (s.structuralHom (q ≫ f) (a ≫ g i) (b ≫ g j) hai hbj) ≫ aj.hom) ≫ gj.hom) ≫ hj.inv
    exact atlasFlattenSquare ai gi bi hi aj gj bj hj
      (A.hom r t (s.structuralHom (q ≫ f) (a ≫ g i) (b ≫ g j) hai hbj))
      (atlasCompAssocIso (s.leg (α i)) (g i) a A.module)
      (atlasCompAssocIso (s.leg (α j)) (g j) b A.module))

/-- The actual pulled-back fppf cover recovers the genuine source datum. -/
def moduleDescentPullbackIso (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (f : Y ⟶ T.base) :
    (fppfDescentBaseChange s.cover f).obj (s.moduleDescentData A) ≅
      (s.pullback f).moduleDescentData A :=
  s.baseChangeDataIso A f (s.cover.pullback₁ f) id
    (fun i => s.cover.pullbackHom f i) (fun i => s.cover.pullbackHom_map f i)

end StackAtlasLocalLifts


namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The source datum comparison is the actual inverse composition
constraint on each original atlas module component. -/
theorem baseChangeDataIso_hom (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (f : Y ⟶ T.base) (C : FppfCover.{u,u} Y) (α : C.I₀ → s.cover.I₀)
    (g : ∀ i, C.X i ⟶ s.cover.X (α i)) (w : ∀ i, g i ≫ s.cover.f (α i) = C.f i ≫ f)
    (i : C.I₀) :
    (s.baseChangeDataIso A f C α g w).hom.hom i =
      (Q.mapComp' (s.leg (α i)).op.toLoc (g i).op.toLoc
        (g i ≫ s.leg (α i)).op.toLoc).inv.toNatTrans.app A.module := rfl

/-- The actual pullback comparison retains the original source module
and its native pullback composition on each cover piece. -/
theorem moduleDescentPullbackIso_hom (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (f : Y ⟶ T.base) (i : s.cover.I₀) :
    (s.moduleDescentPullbackIso A f).hom.hom i =
      (Q.mapComp' (s.leg i).op.toLoc (s.cover.pullbackHom f i).op.toLoc
        (s.cover.pullbackHom f i ≫ s.leg i).op.toLoc).inv.toNatTrans.app A.module := rfl

/-- Vertical structure transport changes no component of the original
source datum. -/
theorem transportDataIso_hom (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t) (i : s.cover.I₀) :
    (s.transportDataIso A e).hom.hom i =
      𝟙 ((Q.map (s.leg i).op.toLoc).toFunctor.obj A.module) := rfl

end StackAtlasLocalLifts

end SHIGURE.SchemeDescent
