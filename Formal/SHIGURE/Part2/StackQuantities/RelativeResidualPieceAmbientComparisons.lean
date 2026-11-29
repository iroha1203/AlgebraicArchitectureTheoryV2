import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceBaseGeometry
import Formal.SHIGURE.Part2.Schemes.DescentComparisons
import Formal.SHIGURE.Part2.Schemes.FppfDescentData

/-! # Original overlap maps into the canonical ambient descent datum

The ordinary coherence of a Cartesian stack module compares its transitions
on the two actual projections of an original covering overlap. Consequently
any original source square becomes a square with the canonical descent datum
after the chart ambient modules are identified with pullbacks from the base.

## Implementation notes

The proof first uses arbitrary structural arrows and the native pullback
congruence to identify equal composites. Only then are the original overlap
arrows substituted. Cancellation uses the actual Cartesian ambient maps,
while the source map remains arbitrary.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceAmbientComparisons
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceBaseGeometry
universe u

/-- Pullback congruence identifies any dependent family of ordinary module
maps over equal indexing data, without expanding any structural category. -/
private theorem pullbackCongr_transition {X Y : Scheme.{u}}
    (M : X.Modules) (N : Y.Modules) {D : Type*} (base : D → (Y ⟶ X))
    (p : ∀ d, (Scheme.Modules.pullback (base d)).obj M ⟶ N)
    {a b : D} (equal : a = b) :
    (Scheme.Modules.pullbackCongr (congrArg base equal)).hom.app M ≫ p b = p a := by
  cases equal
  change (𝟙 _) ≫ p a = p a
  exact Category.id_comp _

/-- Equality of ordinary structural arrows identifies their original module
transitions through the native pullback congruence. -/
private theorem transition_congr {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) {T S : CoGrothendieck F} {a b : S ⟶ T} (equal : a = b) :
    (Scheme.Modules.pullbackCongr (congrArg CoGrothendieck.Hom.base equal)).hom.app (E.module T) ≫
      E.transition b = E.transition a := by
  exact pullbackCongr_transition (E.module T) (E.module S)
    CoGrothendieck.Hom.base (fun f => E.transition f) equal

/-- The canonical descent comparison is preserved by any ordinary fiber
functor, before any concrete module pullback is substituted. -/
private theorem canonicalComparison_map {C : Type*} [Category C]
    {G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    {ι : Type*} {X T : C} {U : ι → C} {f : ∀ i, U i ⟶ X}
    (M : G.obj (.mk (op X))) (c : T ⟶ X) {i j : ι}
    (a : T ⟶ U i) (b : T ⟶ U j) (ha : a ≫ f i = c) (hb : b ≫ f j = c)
    {D : Type*} [Category D] (H : G.obj (.mk (op T)) ⥤ D) :
    H.map (((G.toDescentData f).obj M).hom c a b ha hb) =
      H.map ((G.mapComp' (f i).op.toLoc a.op.toLoc c.op.toLoc
        (congrArg (fun g => g.op.toLoc) ha)).inv.toNatTrans.app M) ≫
      H.map ((G.mapComp' (f j).op.toLoc b.op.toLoc c.op.toLoc
        (congrArg (fun g => g.op.toLoc) hb)).hom.toNatTrans.app M) := by
  change H.map ((DescentData.ofObj (F := G) (f := f) M).hom c a b ha hb) = _
  simp only [DescentData.ofObj_hom, Functor.map_comp]

/-- Forgetting quasi-coherence reads the canonical descent comparison as the
two original native pullback-composition comparisons. -/
private theorem canonicalComparison_forget {X T : Scheme.{u}} {ι : Type u}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X)))
    (c : T ⟶ X) {i j : ι} (a : T ⟶ U i) (b : T ⟶ U j)
    (ha : a ≫ f i = c) (hb : b ≫ f j = c) :
    (((quasiCoherentModulesPseudofunctor.toDescentData f).obj M).hom c a b ha hb).hom =
      ((Scheme.Modules.pullbackComp a (f i)).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr ha).hom.app M.obj) ≫
      ((Scheme.Modules.pullbackCongr hb.symm).hom.app M.obj ≫
        (Scheme.Modules.pullbackComp b (f j)).inv.app M.obj) := by
  exact (canonicalComparison_map (G := quasiCoherentModulesPseudofunctor) (f := f)
    M c a b ha hb (quasiCoherentModulesProperty.prop (.mk (op T))).ι).trans (congrArg₂ (· ≫ ·)
    (quasiCoherentMapComp'_inv a (f i) c ha M)
    (quasiCoherentMapComp'_hom b (f j) c hb M))

/-- The identity native pullback congruence has identity components. This
normalizes the first factor in the original canonical pair comparison. -/
private theorem pullbackCongr_rfl_app {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := rfl

/-- The canonical pair comparison is normalized on arbitrary schemes before
an actual geometric overlap is substituted, keeping native kernel checks small. -/
private theorem canonicalPair_forget {X T : Scheme.{u}} {ι : Type u}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) (i j : ι)
    (a : T ⟶ U i) (b : T ⟶ U j) (equal : a ≫ f i = b ≫ f j) :
    (((quasiCoherentModulesPseudofunctor.toDescentData f).obj M).hom
      (a ≫ f i) a b rfl equal.symm).hom =
      (Scheme.Modules.pullbackComp a (f i)).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr equal).hom.app M.obj ≫
        (Scheme.Modules.pullbackComp b (f j)).inv.app M.obj := by
  refine (canonicalComparison_forget U f M (a ≫ f i) (i := i) (j := j)
    a b rfl equal.symm).trans ?_
  rw [pullbackCongr_rfl_app, Category.comp_id]

/-- Coherent transitions along two equal structural composites determine
the ambient pair equation before concrete covering geometry is substituted. -/
private theorem coherent_pair_factorization {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCoh : E.IsCoherent)
    {T Ti Tj Ty : CoGrothendieck F} (fi : Ti ⟶ T) (fj : Tj ⟶ T)
    (gi : Ty ⟶ Ti) (gj : Ty ⟶ Tj) (equal : gi ≫ fi = gj ≫ fj) :
    ((Scheme.Modules.pullbackComp gi.base fi.base).hom.app (E.module T) ≫
        (Scheme.Modules.pullbackCongr (congrArg CoGrothendieck.Hom.base equal)).hom.app (E.module T) ≫
        (Scheme.Modules.pullbackComp gj.base fj.base).inv.app (E.module T)) ≫
        (Scheme.Modules.pullback gj.base).map (E.transition fj) ≫ E.transition gj =
      (Scheme.Modules.pullback gi.base).map (E.transition fi) ≫ E.transition gi := by
  have coherence := transition_congr E equal
  rw [hCoh.2 gi fi, hCoh.2 gj fj] at coherence
  have composed := congrArg
    ((Scheme.Modules.pullbackComp gi.base fi.base).hom.app (E.module T) ≫ ·) coherence
  simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using composed

variable {F : StackGeometry.SchemePF.{u}} (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) (cover : FppfCover.{u,u} X)

include hCoh

/-- API for the original covering overlap: the canonical ambient descent map
commutes with the two original stack transitions. This follows from the
ordinary composition law and the equal structural composites. -/
theorem ambientOverlap_transition (i j : cover.I₀) :
    (descentOverlapIso ((fppfModuleComparison cover).obj ⟨E.module ⟨X, x⟩, hQC ⟨X, x⟩⟩) i j).hom.hom ≫
        (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).map
          (E.transition (CoGrothendieck.cartesianLift x (cover.f j))) ≫
        E.transition (overlapRight x cover i j) =
      (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).map
          (E.transition (CoGrothendieck.cartesianLift x (cover.f i))) ≫
        E.transition (overlapLeft x cover i j) := by
  let gi := overlapLeft x cover i j
  let gj := overlapRight x cover i j
  let fi := CoGrothendieck.cartesianLift x (cover.f i)
  let fj := CoGrothendieck.cartesianLift x (cover.f j)
  have equal : gi ≫ fi = gj ≫ fj :=
    (overlapLeft_atlas x cover i j).trans (overlapRight_atlas x cover i j).symm
  have canonical := canonicalPair_forget (X := X)
    (T := pullback (cover.f i) (cover.f j)) (ι := cover.I₀) cover.X cover.f
    ⟨E.module ⟨X, x⟩, hQC ⟨X, x⟩⟩
    i j (pullback.fst (cover.f i) (cover.f j))
    (pullback.snd (cover.f i) (cover.f j)) pullback.condition
  refine (congrArg
    (fun k : (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).obj
          ((Scheme.Modules.pullback (cover.f i)).obj (E.module ⟨X, x⟩)) ⟶
        (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).obj
          ((Scheme.Modules.pullback (cover.f j)).obj (E.module ⟨X, x⟩)) =>
      k ≫ (Scheme.Modules.pullback gj.base).map (E.transition fj) ≫ E.transition gj) canonical).trans ?_
  exact coherent_pair_factorization E hCoh fi fj gi gj equal

/-- API for a source inclusion on the original overlap: an original transition
square gives the canonical ambient descent square after the actual Cartesian
chart comparisons are inverted. The original source map is retained. -/
theorem ambientOverlap_inclusion_comm (i j : cover.I₀)
    (Mi : (cover.X i).Modules) (Mj : (cover.X j).Modules)
    (mi : Mi ⟶ E.module (CoGrothendieck.domainCartesianLift x (cover.f i)))
    (mj : Mj ⟶ E.module (CoGrothendieck.domainCartesianLift x (cover.f j)))
    (θ : (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).obj Mi ⟶
      (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).obj Mj)
    (rawSquare : θ ≫ (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).map mj ≫
        E.transition (overlapRight x cover i j) =
      (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).map mi ≫
        E.transition (overlapLeft x cover i j)) :
    letI := hCart (CoGrothendieck.cartesianLift x (cover.f i))
    letI := hCart (CoGrothendieck.cartesianLift x (cover.f j))
    θ ≫ (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).map
        (mj ≫ (asIso (E.transition (CoGrothendieck.cartesianLift x (cover.f j)))).inv) =
      (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).map
        (mi ≫ (asIso (E.transition (CoGrothendieck.cartesianLift x (cover.f i)))).inv) ≫
      (descentOverlapIso ((fppfModuleComparison cover).obj ⟨E.module ⟨X, x⟩, hQC ⟨X, x⟩⟩) i j).hom.hom := by
  letI := hCart (CoGrothendieck.cartesianLift x (cover.f i))
  letI := hCart (CoGrothendieck.cartesianLift x (cover.f j))
  letI := hCart (overlapRight x cover i j)
  apply (cancel_mono
    ((Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).map
      (E.transition (CoGrothendieck.cartesianLift x (cover.f j))) ≫
      E.transition (overlapRight x cover i j))).1
  simp only [Functor.map_comp, Category.assoc]
  rw [ambientOverlap_transition E hQC hCoh x cover i j]
  simp only [← Functor.map_comp_assoc, asIso_inv, IsIso.inv_hom_id]
  exact rawSquare

end SHIGURE.StackQuantities.ResidualPieceAmbientComparisons
