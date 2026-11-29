import Formal.SHIGURE.Part2.StackQuantities.PrimitiveTypes
import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Schemes.Effective.FppfStack
import Formal.SHIGURE.Part2.Schemes.FppfDescentBaseChange
import Formal.SHIGURE.Part2.Schemes.CoreDescent

/-! # Quasi-coherent modules from an actual representable fppf atlas action

The primitive module lives on the atlas. Its action is evaluated only on
actual arrows between pullbacks of the atlas point. Modules on all stack
tests and their pullback maps are constructed by effective fppf descent.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Pseudofunctor.StrongTrans
universe u

/-- The pseudofunctor of quasi-coherent modules and native scheme pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Pulling structural arrows along a scheme map preserves composition after the specified composite identifications. -/
theorem stackAtlasPullHom_comp
    {P : StackGeometry.SchemePF.{u}} {X₁ X₂ X₃ Y Y' : Scheme.{u}}
    {M₁ : P.obj (.mk (op X₁))} {M₂ : P.obj (.mk (op X₂))}
    {M₃ : P.obj (.mk (op X₃))} {a : Y ⟶ X₁} {b : Y ⟶ X₂} {c : Y ⟶ X₃}
    (α : (P.map a.op.toLoc).toFunctor.obj M₁ ⟶ (P.map b.op.toLoc).toFunctor.obj M₂)
    (β : (P.map b.op.toLoc).toFunctor.obj M₂ ⟶ (P.map c.op.toLoc).toFunctor.obj M₃)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂) (gc : Y' ⟶ X₃)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb) (hc : g ≫ c = gc) :
    pullHom (α ≫ β) g ga gc ha hc =
      pullHom α g ga gb ha hb ≫ pullHom β g gb gc hb hc := by
  let A := (Cat.Hom.toNatIso (P.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc (by aesop))).app M₁
  let B := (Cat.Hom.toNatIso (P.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc (by aesop))).app M₂
  let C := (Cat.Hom.toNatIso (P.mapComp' c.op.toLoc g.op.toLoc gc.op.toLoc (by aesop))).app M₃
  change A.hom ≫ (P.map g.op.toLoc).toFunctor.map (α ≫ β) ≫ C.inv =
    (A.hom ≫ (P.map g.op.toLoc).toFunctor.map α ≫ B.inv) ≫
      (B.hom ≫ (P.map g.op.toLoc).toFunctor.map β ≫ C.inv)
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Pulling an identity structural arrow gives the identity on the identified composite pullback. -/
theorem stackAtlasPullHom_identity
    {P : StackGeometry.SchemePF.{u}} {X Y Y' : Scheme.{u}}
    {M : P.obj (.mk (op X))} {a : Y ⟶ X} (g : Y' ⟶ Y)
    (ga : Y' ⟶ X) (ha : g ≫ a = ga) :
    pullHom (𝟙 ((P.map a.op.toLoc).toFunctor.obj M)) g ga ga ha ha = 𝟙 _ := by
  let A := (Cat.Hom.toNatIso (P.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc (by aesop))).app M
  change A.hom ≫ (P.map g.op.toLoc).toFunctor.map (𝟙 _) ≫ A.inv = 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  change A.hom ≫ (𝟙 ((P.map a.op.toLoc ≫ P.map g.op.toLoc).toFunctor.obj M)) ≫ A.inv = 𝟙 _
  rw [Category.id_comp]
  exact A.hom_inv_id

/-- Pull an isomorphism between two atlas pullbacks to the specified composite scheme maps. -/
def stackAtlasPullIso
    {P : StackGeometry.SchemePF.{u}} {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : P.obj (.mk (op X₁))} {M₂ : P.obj (.mk (op X₂))}
    {a : Y ⟶ X₁} {b : Y ⟶ X₂}
    (α : (P.map a.op.toLoc).toFunctor.obj M₁ ≅ (P.map b.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    (P.map ga.op.toLoc).toFunctor.obj M₁ ≅ (P.map gb.op.toLoc).toFunctor.obj M₂ where
  hom := pullHom α.hom g ga gb ha hb
  inv := pullHom α.inv g gb ga hb ha
  hom_inv_id := by rw [← stackAtlasPullHom_comp, α.hom_inv_id, stackAtlasPullHom_identity]
  inv_hom_id := by rw [← stackAtlasPullHom_comp, α.inv_hom_id, stackAtlasPullHom_identity]

/-- An atlas module with an actual groupoid action. No modules on general
stack tests, descent objects, or global coherence witnesses are primitive. -/
structure StackAtlasModuleAction (F : StackGeometry.SchemePF.{u}) {X : Scheme.{u}}
    (x : F.obj (.mk (op X))) where
  module : Q.obj (.mk (op X))
  hom {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
      (Q.map a.op.toLoc).toFunctor.obj module ⟶ (Q.map b.op.toLoc).toFunctor.obj module
  hom_id {Y : Scheme.{u}} (a : Y ⟶ X) : hom a a (𝟙 _) = 𝟙 _
  hom_comp {Y : Scheme.{u}} (a b c : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ⟶ (F.map c.op.toLoc).toFunctor.obj x) :
      hom a b α ≫ hom b c β = hom a c (α ≫ β)
  pullHom_hom {Y Y' : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Y' ⟶ Y) (ga gb : Y' ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
      pullHom (hom a b α) g ga gb ha hb = hom ga gb (pullHom α g ga gb ha hb)

namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} (A : StackAtlasModuleAction F x)

/-- A genuine structural isomorphism acts by an isomorphism of the
original pulled-back source modules. -/
def iso {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    (Q.map a.op.toLoc).toFunctor.obj A.module ≅ (Q.map b.op.toLoc).toFunctor.obj A.module where
  hom := A.hom a b α.hom
  inv := A.hom b a α.inv
  hom_inv_id := by rw [A.hom_comp, α.hom_inv_id, A.hom_id]
  inv_hom_id := by rw [A.hom_comp, α.inv_hom_id, A.hom_id]

end StackAtlasModuleAction

/-- Ordinary local lifts of a test structure to an atlas on a specified
fppf cover. The comparisons retain the original stack structures. -/
structure StackAtlasLocalLifts (F : StackGeometry.SchemePF.{u}) {X : Scheme.{u}}
    (x : F.obj (.mk (op X))) (T : CoGrothendieck F) where
  cover : FppfCover.{u,u} T.base
  leg (i : cover.I₀) : cover.X i ⟶ X
  comparison (i : cover.I₀) :
    (F.map (leg i).op.toLoc).toFunctor.obj x ≅
      (F.map (cover.f i).op.toLoc).toFunctor.obj T.fiber

/-- Representability and native flat/LFP/surjectivity of the atlas
construct actual local lifts of every test scheme. -/
theorem stackAtlasLocalLifts_nonempty (F : StackGeometry.SchemePF.{u})
    {X : Scheme.{u}} (x : F.obj (.mk (op X)))
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (T : CoGrothendieck F) : Nonempty (StackAtlasLocalLifts F x T) := by
  obtain ⟨r, hr⟩ := atlas T.base T.fiber
  letI : Flat r.projection := hr.1
  letI : LocallyOfFinitePresentation r.projection := hr.2.1
  letI : Surjective r.projection := hr.2.2
  let cover : FppfCover.{u,u} T.base :=
    Precoverage.ZeroHypercover.singleton r.projection
      ((Scheme.singleton_mem_precoverage_iff FppfComponent r.projection).2
        ⟨r.projection.surjective, ⟨inferInstance, inferInstance⟩⟩)
  let z := (r.equivalence.hom.app (.mk (op r.total))).toFunctor.obj ⟨⟨𝟙 r.total⟩⟩
  have hp : z.obj.right.down.as = r.projection := by
    have eq := Discrete.eq_of_hom
      ((r.over.hom.as.app (.mk (op r.total))).toNatTrans.app ⟨⟨𝟙 r.total⟩⟩)
    simpa [z, StackGeometry.twoFiberProjection₂, StackGeometry.representedSchemeMap,
      StackGeometry.liftedDiscrete] using eq
  haveI : IsIso z.obj.hom := z.property
  have he : ((StackGeometry.schemePoint F T.fiber).app (.mk (op r.total))).toFunctor.obj z.obj.right =
      (F.map r.projection.op.toLoc).toFunctor.obj T.fiber := by
    change (F.map z.obj.right.down.as.op.toLoc).toFunctor.obj T.fiber = _
    rw [hp]
  exact ⟨⟨cover, fun _ => z.obj.left.down.as, fun _ => asIso z.obj.hom ≪≫ eqToIso he⟩⟩

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
  (L : StackAtlasLocalLifts F x T)

/-- Compare two atlas lifts over one test via their isomorphisms to the common test structure. -/
def structuralHom {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) :
    (F.map (a ≫ L.leg i).op.toLoc).toFunctor.obj x ⟶
      (F.map (b ≫ L.leg j).op.toLoc).toFunctor.obj x :=
  (stackAtlasPullIso (L.comparison i) a (a ≫ L.leg i) q rfl ha).hom ≫
    (stackAtlasPullIso (L.comparison j) b (b ≫ L.leg j) q rfl hb).inv

/-- The structural comparison of an atlas lift with itself is the identity. -/
theorem structuralHom_self {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i : L.cover.I₀} (a : Y ⟶ L.cover.X i) (ha : a ≫ L.cover.f i = q) :
    L.structuralHom q a a ha ha = 𝟙 _ := by
  exact (stackAtlasPullIso (L.comparison i) a (a ≫ L.leg i) q rfl ha).hom_inv_id

/-- Structural comparisons through a common test compose to the direct comparison of lifts. -/
theorem structuralHom_comp {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j k : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (c : Y ⟶ L.cover.X k) (ha : a ≫ L.cover.f i = q)
    (hb : b ≫ L.cover.f j = q) (hc : c ≫ L.cover.f k = q) :
    L.structuralHom q a b ha hb ≫ L.structuralHom q b c hb hc =
      L.structuralHom q a c ha hc := by
  simp only [structuralHom, Category.assoc, Iso.inv_hom_id_assoc]

/-- Pulling a structural comparison to a further test agrees with comparing the pulled-back lifts. -/
theorem structuralHom_pullback {Y Y' : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) (g : Y' ⟶ Y) :
    pullHom (L.structuralHom q a b ha hb) g
        ((g ≫ a) ≫ L.leg i) ((g ≫ b) ≫ L.leg j)
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm =
      L.structuralHom (g ≫ q) (g ≫ a) (g ≫ b)
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) ha))
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hb)) := by
  change pullHom
    (pullHom (L.comparison i).hom a (a ≫ L.leg i) q rfl ha ≫
      pullHom (L.comparison j).inv b q (b ≫ L.leg j) hb rfl) g
        ((g ≫ a) ≫ L.leg i) ((g ≫ b) ≫ L.leg j) _ _ = _
  rw [stackAtlasPullHom_comp _ _ g _ (g ≫ q) _ (Category.assoc _ _ _).symm
    rfl (Category.assoc _ _ _).symm]
  simp only [pullHom_pullHom]
  rfl

/-- Apply the atlas module action to the structural arrow between the composite atlas lifts. -/
private def moduleRawHom (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) :
    (Q.map (a ≫ L.leg i).op.toLoc).toFunctor.obj A.module ⟶
      (Q.map (b ≫ L.leg j).op.toLoc).toFunctor.obj A.module :=
  A.hom _ _ (L.structuralHom q a b ha hb)

/-- The action on a lift compared with itself is the identity of its composite module pullback. -/
private theorem moduleRawHom_self (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) {i : L.cover.I₀} (a : Y ⟶ L.cover.X i)
    (ha : a ≫ L.cover.f i = q) : L.moduleRawHom A q a a ha ha = 𝟙 _ := by
  rw [moduleRawHom, structuralHom_self, A.hom_id]

/-- The action compares three composite module pullbacks by the direct comparison after composition. -/
private theorem moduleRawHom_comp (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) {i j k : L.cover.I₀}
    (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j) (c : Y ⟶ L.cover.X k)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) (hc : c ≫ L.cover.f k = q) :
    L.moduleRawHom A q a b ha hb ≫ L.moduleRawHom A q b c hb hc =
      L.moduleRawHom A q a c ha hc := by
  rw [moduleRawHom, moduleRawHom, moduleRawHom, A.hom_comp, structuralHom_comp]

/-- The action comparison on composite atlas pullbacks commutes with further scheme pullback. -/
private theorem moduleRawHom_pullback (A : StackAtlasModuleAction F x)
    {Y Y' : Scheme.{u}} (q : Y ⟶ T.base) {i j : L.cover.I₀}
    (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) (g : Y' ⟶ Y) :
    pullHom (L.moduleRawHom A q a b ha hb) g
        ((g ≫ a) ≫ L.leg i) ((g ≫ b) ≫ L.leg j)
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm =
      L.moduleRawHom A (g ≫ q) (g ≫ a) (g ≫ b)
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) ha))
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hb)) := by
  rw [moduleRawHom, A.pullHom_hom, structuralHom_pullback]
  rfl

end StackAtlasLocalLifts

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
  (L : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)

/-- Convert the action on composite atlas pullbacks into a map between iterated chart-module pullbacks. -/
private def moduleOverlap {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) :
    (Q.map a.op.toLoc).toFunctor.obj ((Q.map (L.leg i).op.toLoc).toFunctor.obj A.module) ⟶
      (Q.map b.op.toLoc).toFunctor.obj ((Q.map (L.leg j).op.toLoc).toFunctor.obj A.module) :=
  (Q.mapComp' (L.leg i).op.toLoc a.op.toLoc (a ≫ L.leg i).op.toLoc).inv.toNatTrans.app _ ≫
    L.moduleRawHom A q a b ha hb ≫
      (Q.mapComp' (L.leg j).op.toLoc b.op.toLoc (b ≫ L.leg j).op.toLoc).hom.toNatTrans.app _

/-- The overlap map from a chart-module pullback to itself is the identity. -/
private theorem moduleOverlap_self {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i : L.cover.I₀} (a : Y ⟶ L.cover.X i) (ha : a ≫ L.cover.f i = q) :
    L.moduleOverlap A q a a ha ha = 𝟙 _ := by
  rw [moduleOverlap, moduleRawHom_self]
  simp only [Category.id_comp, ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  rfl

/-- The iterated chart-module overlap maps satisfy the descent composition law. -/
private theorem moduleOverlap_comp {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j k : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (c : Y ⟶ L.cover.X k) (ha : a ≫ L.cover.f i = q)
    (hb : b ≫ L.cover.f j = q) (hc : c ≫ L.cover.f k = q) :
    L.moduleOverlap A q a b ha hb ≫ L.moduleOverlap A q b c hb hc =
      L.moduleOverlap A q a c ha hc := by
  dsimp only [moduleOverlap]
  rw [Category.assoc, Category.assoc, ← reassoc_of% Cat.Hom₂.comp_app]
  simp only [Iso.hom_inv_id, Cat.Hom₂.id_app, Category.id_comp]
  rw [← Category.assoc (L.moduleRawHom A q a b ha hb), moduleRawHom_comp]

/-- The chart-module overlap map is preserved by further scheme pullback. -/
private theorem moduleOverlap_pullback {Y Y' : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) (g : Y' ⟶ Y) :
    pullHom (L.moduleOverlap A q a b ha hb) g (g ≫ a) (g ≫ b) rfl rfl =
      L.moduleOverlap A (g ≫ q) (g ≫ a) (g ≫ b)
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) ha))
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hb)) := by
  dsimp only [moduleOverlap]
  rw [← L.moduleRawHom_pullback A q a b ha hb g]
  dsimp only [pullHom]
  simp only [Functor.map_comp, Category.assoc]
  rw [Q.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app_assoc _ _ _ _ _ _ _ _ (by cat_disch),
    mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app _ _ _ _ _ _ _ _ _ (by cat_disch)]

/-- The actual groupoid action and the original local structural comparisons
generate the full quasi-coherent module descent datum on a test cover. -/
def moduleDescentData : FppfModuleDescentData L.cover where
  obj i := (Q.map (L.leg i).op.toLoc).toFunctor.obj A.module
  hom _ q _ _ a b ha hb := L.moduleOverlap A q a b ha hb
  pullHom_hom _ _ g q q' hq _ _ a b ha hb ga gb hga hgb := by
    subst q'
    subst ga
    subst gb
    exact L.moduleOverlap_pullback A q a b ha hb g
  hom_self _ q _ a ha := L.moduleOverlap_self A q a ha
  hom_comp _ q _ _ _ a b c ha hb hc := L.moduleOverlap_comp A q a b c ha hb hc

/-- The overlap formula uses the original structural groupoid arrow
and the given atlas-module action, with actual composition constraints. -/
theorem moduleDescentData_hom {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) :
    (L.moduleDescentData A).hom q a b ha hb =
      (Q.mapComp' (L.leg i).op.toLoc a.op.toLoc (a ≫ L.leg i).op.toLoc).inv.toNatTrans.app _ ≫
        A.hom _ _ (L.structuralHom q a b ha hb) ≫
          (Q.mapComp' (L.leg j).op.toLoc b.op.toLoc (b ≫ L.leg j).op.toLoc).hom.toNatTrans.app _ := rfl

/-- Effective descent constructs the full original source over this test.
It is never replaced by the image of a map into an ambient module. -/
def descendedModule : Q.obj (.mk (op T.base)) := by
  letI := fppfModuleComparison_isEquivalence L.cover
  exact (fppfModuleComparison L.cover).objPreimage (L.moduleDescentData A)

/-- The effective-descent counit recovers the generated source datum. -/
def descendedModuleComparison :
    (fppfModuleComparison L.cover).obj (L.descendedModule A) ≅ L.moduleDescentData A := by
  letI := fppfModuleComparison_isEquivalence L.cover
  exact (fppfModuleComparison L.cover).objObjPreimageIso (L.moduleDescentData A)

/-- Each atlas lift recovers the original pulled-back atlas module. -/
def descendedLocalIso (i : L.cover.I₀) :
    (Q.map (L.cover.f i).op.toLoc).toFunctor.obj (L.descendedModule A) ≅
      (Q.map (L.leg i).op.toLoc).toFunctor.obj A.module :=
  (descentEvaluation Q L.cover.f i).mapIso (L.descendedModuleComparison A)

attribute [irreducible] descendedModule

end StackAtlasLocalLifts

namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} (A : StackAtlasModuleAction F x)
  (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
    (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))

/-- The actual atlas test fibre chooses one fppf cover, its atlas maps,
and its original structural isomorphisms. -/
def testLifts (T : CoGrothendieck F) : StackAtlasLocalLifts F x T :=
  (stackAtlasLocalLifts_nonempty F x atlas T).some

/-- The source on each stack test is constructed from the atlas module
and its groupoid action by actual effective descent. -/
def testModule (T : CoGrothendieck F) : T.base.Modules :=
  ((testLifts atlas T).descendedModule A).obj

/-- Effective descent makes the constructed source quasi-coherent on
every test scheme, including nonflat tests. -/
theorem testModule_quasiCoherent (T : CoGrothendieck F) :
    IsQuasiCoherentModule (A.testModule atlas T) :=
  ((testLifts atlas T).descendedModule A).property

end StackAtlasModuleAction

end SHIGURE.SchemeDescent
