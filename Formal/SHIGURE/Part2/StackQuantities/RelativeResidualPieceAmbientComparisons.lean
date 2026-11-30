import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceBaseGeometry
import Formal.SHIGURE.Part2.Schemes.CanonicalDescentComparison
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

/-- Reads the forward map of the overlap isomorphism on the fiber product of two charts. -/
private theorem descentOverlap_hom {C : Type*} [Category C] [HasPullbacks C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {X : C}
    {ι : Type*} {U : ι → C} {f : ∀ i, U i ⟶ X} (D : P.DescentData f) (i j : ι) :
    (descentOverlapIso D i j).hom = D.hom (pullback.fst (f i) (f j) ≫ f i)
      (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) rfl pullback.condition.symm := rfl

/-- Specializes the canonical pair comparison to the fiber product used by the residual-cover
descent datum. -/
private theorem canonicalCoverOverlap {X : Scheme.{u}} (cover : FppfCover.{u,u} X)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op X))) (i j : cover.I₀) :
    (descentOverlapIso ((fppfModuleComparison cover).obj M) i j).hom.hom =
      (Scheme.Modules.pullbackComp (pullback.fst (cover.f i) (cover.f j)) (cover.f i)).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr (pullback.condition (f := cover.f i) (g := cover.f j))).hom.app M.obj ≫
        (Scheme.Modules.pullbackComp (pullback.snd (cover.f i) (cover.f j)) (cover.f j)).inv.app M.obj :=
  (congrArg (fun m => m.hom) (descentOverlap_hom quasiCoherentModulesPseudofunctor
    ((fppfModuleComparison cover).obj M) i j)).trans
    (canonicalPair_forget cover.X cover.f M i j _ _ pullback.condition)

/-- Reindex a comparison component along the two presentations of its base arrows. -/
private theorem reindex_comparison {I : Type*} {C : Type*} [Category C] {V : I → C}
    (cmp : ∀ {a b : I}, a = b → (V a ⟶ V b)) {a b a' b' : I}
    (ha : a = a') (hb : b = b') (h : a = b) (h' : a' = b') :
    HEq (cmp h) (cmp h') := by
  subst a'
  subst b'
  rfl

/-- Express both transition equations in their composition frames before cancellation. -/
private theorem compareTransitions {C : Type*} [Category* C] {A B D E Z : C}
    (a : A ≅ B) (b : E ≅ D) (k : B ⟶ D) (s : A ⟶ Z) (t : E ⟶ Z)
    (u : B ⟶ Z) (v : D ⟶ Z) (k₀ : B ⟶ D) (h : k₀ ≫ v = u) (hk : k₀ = k)
    (hu : u = a.inv ≫ s) (hv : v = b.inv ≫ t) :
    (a.hom ≫ k ≫ b.inv) ≫ t = s := by
  rw [hk, hu, hv] at h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg (a.hom ≫ ·) h

/-- Coherent transitions along two equal structural composites determine
the ambient pair equation before concrete covering geometry is substituted. -/
private theorem coherent_pair_factorization {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCoh : E.IsCoherent)
    {T Ti Tj Ty : CoGrothendieck F} (fi : Ti ⟶ T) (fj : Tj ⟶ T)
    (gi : Ty ⟶ Ti) (gj : Ty ⟶ Tj) (equal : gi ≫ fi = gj ≫ fj)
    (w : gi.base ≫ fi.base = gj.base ≫ fj.base) :
    ((Scheme.Modules.pullbackComp gi.base fi.base).hom.app (E.module T) ≫
        (Scheme.Modules.pullbackCongr w).hom.app (E.module T) ≫
        (Scheme.Modules.pullbackComp gj.base fj.base).inv.app (E.module T)) ≫
        (Scheme.Modules.pullback gj.base).map (E.transition fj) ≫ E.transition gj =
      (Scheme.Modules.pullback gi.base).map (E.transition fi) ≫ E.transition gi := by
  exact compareTransitions
    ((Scheme.Modules.pullbackComp gi.base fi.base).app (E.module T))
    ((Scheme.Modules.pullbackComp gj.base fj.base).app (E.module T))
    ((Scheme.Modules.pullbackCongr w).hom.app (E.module T)) _ _
    (E.transition (gi ≫ fi)) (E.transition (gj ≫ fj)) _ (transition_congr E equal)
    (eq_of_heq (reindex_comparison
      (V := fun a : Ty.base ⟶ T.base => (Scheme.Modules.pullback a).obj (E.module T))
      (fun {a b} e => (Scheme.Modules.pullbackCongr (f := a) (g := b) e).hom.app (E.module T))
      (a := (gi ≫ fi).base) (b := (gj ≫ fj).base)
      (a' := gi.base ≫ fi.base) (b' := gj.base ≫ fj.base)
      rfl rfl (congrArg CoGrothendieck.Hom.base equal) w))
    (hCoh.2 gi fi) (hCoh.2 gj fj)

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
  have canonical := canonicalCoverOverlap cover ⟨E.module ⟨X, x⟩, hQC ⟨X, x⟩⟩ i j
  refine (congrArg
    (fun k : (Scheme.Modules.pullback (pullback.fst (cover.f i) (cover.f j))).obj
          ((Scheme.Modules.pullback (cover.f i)).obj (E.module ⟨X, x⟩)) ⟶
        (Scheme.Modules.pullback (pullback.snd (cover.f i) (cover.f j))).obj
          ((Scheme.Modules.pullback (cover.f j)).obj (E.module ⟨X, x⟩)) =>
      k ≫ (Scheme.Modules.pullback gj.base).map (E.transition fj) ≫ E.transition gj) canonical).trans ?_
  exact coherent_pair_factorization E hCoh fi fj gi gj equal pullback.condition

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
