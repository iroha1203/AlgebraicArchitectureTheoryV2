import Formal.SHIGURE.Part2.MinimalScheme.LinearLaws
import Formal.SHIGURE.Part2.MinimalScheme.HomBundleNaturality
import Formal.SHIGURE.Part2.MinimalScheme.GrassmannScheme
import Formal.SHIGURE.Part2.MinimalScheme.ModuleMapGeometry
import Formal.SHIGURE.Part2.MinimalScheme.FiniteLocallyFreeIsomorphism
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence
import Formal.SHIGURE.Part2.MinimalRing.Systems
import Formal.SHIGURE.Part2.Families.SchemeLaws
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Grassmannian
import Mathlib.CategoryTheory.Subobject.Basic

/-!
# The Grassmann presentation of minimal realizations

Theorem 6.12 is specified on all test schemes, using the actual quotient
Grassmannian, the short-reachability open, the kernel-operation zero
scheme, the observation vector bundle, the written linear-Law zero
scheme, and the finite dual-observation open.

## Implementation notes

Written Laws are pairs of typed linear expressions in the actual input,
operation, and output maps. Their syntax includes finite addition,
scalar multiplication, and composition. Scheme satisfaction is tested
using actual affine sections and the coefficient map of the test scheme.
The geometric construction supplies the universal system and its rank,
Law, and minimality properties. The downstream classification and fully
faithful comparisons identify its actual pullback functor.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules SHIGURE.Minimal SHIGURE.SchemeDescent
open scoped BigOperators

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u}
variable {X Y : Scheme.{u}} {p q : S → ℕ}
variable {k R : Type u} [CommRing k] [CommRing R]

namespace LinearSystem

/-- A morphism preserves actual inputs, operations, and observations. -/
structure Hom (A B : LinearSystem X Op p q) where
  onSort : ∀ s, A.carrier s ⟶ B.carrier s
  input_comm : ∀ s, A.input s ≫ onSort s = B.input s
  operation_comm : ∀ {s t} (e : Op s t), A.operation e ≫ onSort t = onSort s ≫ B.operation e
  observe_comm : ∀ s, onSort s ≫ B.observe s = A.observe s

/-- Actual carrier maps determine a structure-preserving morphism. -/
@[ext] theorem Hom.ext {A B : LinearSystem X Op p q} {f g : Hom A B}
    (h : ∀ s, f.onSort s = g.onSort s) : f = g := by
  cases f
  cases g
  congr
  funext s
  exact h s

/-- The category uses actual structure-preserving carrier maps and their actual composites. -/
instance : Category (LinearSystem X Op p q) where
  Hom := Hom
  id A := ⟨fun _ => 𝟙 _, by simp, by simp, by simp⟩
  comp f g := {
    onSort := fun s => f.onSort s ≫ g.onSort s
    input_comm := by intro s; rw [← Category.assoc, f.input_comm, g.input_comm]
    operation_comm := by
      intro s t e
      rw [← Category.assoc, f.operation_comm, Category.assoc, g.operation_comm, ← Category.assoc]
    observe_comm := by intro s; rw [Category.assoc, g.observe_comm, f.observe_comm] }
  id_comp := by intros; ext; simp
  comp_id := by intros; ext; simp
  assoc := by intros; ext; simp [Category.assoc]

/-- Preservation of primitive operations entails preservation of every actual typed word. -/
@[reassoc] theorem Hom.evaluate_comm {A B : LinearSystem X Op p q} (f : Hom A B)
    {s t : S} (w : Word Op s t) :
    evaluate A w ≫ f.onSort t = f.onSort s ≫ evaluate B w := by
  induction w with
  | nil => simp only [evaluate_nil, Category.id_comp, Category.comp_id]
  | snoc w e ih =>
    rw [evaluate_snoc, evaluate_snoc, Category.assoc, f.operation_comm,
      ← Category.assoc, ih, Category.assoc]

/-- The actual all-word reach map intertwines every structure-preserving carrier map. -/
@[reassoc] theorem Hom.allWordReachMap_comm {A B : LinearSystem X Op p q} (f : Hom A B)
    (s : S) : allWordReachMap A s ≫ f.onSort s = allWordReachMap B s := by
  apply Sigma.hom_ext
  intro w
  rw [ι_allWordReachMap_assoc, f.evaluate_comm,
    ← Category.assoc, f.input_comm, ι_allWordReachMap]

/-- Every actual finite-word reach map intertwines structure-preserving carrier maps. -/
@[reassoc] theorem Hom.boundedWordReachMap_comm {A B : LinearSystem X Op p q} (f : Hom A B)
    (s : S) (d : ℕ) : boundedWordReachMap A s d ≫ f.onSort s = boundedWordReachMap B s d := by
  apply Sigma.hom_ext
  intro w
  rw [ι_boundedWordReachMap_assoc, f.evaluate_comm,
    ← Category.assoc, f.input_comm, ι_boundedWordReachMap]

/-- Actual reachability makes a structure-preserving morphism unique. -/
theorem hom_subsingleton_of_reachable {A B : LinearSystem X Op p q}
    (hA : ∀ s, Epi (allWordReachMap A s)) : Subsingleton (Hom A B) := by
  constructor
  intro f g
  apply Hom.ext
  intro s
  letI := hA s
  apply (cancel_epi (allWordReachMap A s)).1
  exact (f.allWordReachMap_comm s).trans (g.allWordReachMap_comm s).symm

/-- Actual carrier isomorphisms preserving every primitive map give an isomorphism of systems. -/
def isoMk {A B : LinearSystem X Op p q} (e : ∀ s, A.carrier s ≅ B.carrier s)
    (hin : ∀ s, A.input s ≫ (e s).hom = B.input s)
    (hop : ∀ {s t} (a : Op s t), A.operation a ≫ (e t).hom = (e s).hom ≫ B.operation a)
    (hout : ∀ s, (e s).hom ≫ B.observe s = A.observe s) : A ≅ B where
  hom := ⟨fun s => (e s).hom, hin, hop, hout⟩
  inv := {
    onSort := fun s => (e s).inv
    input_comm := by
      intro s
      rw [← hin, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    operation_comm := by
      intro s t a
      apply (cancel_epi (e s).hom).1
      apply (cancel_mono (e t).hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
      exact (hop a).symm
    observe_comm := by
      intro s
      rw [← hout, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
  hom_inv_id := by apply Hom.ext; intro s; exact (e s).hom_inv_id
  inv_hom_id := by apply Hom.ext; intro s; exact (e s).inv_hom_id

/-- Canonical fixed free-coordinate comparisons satisfy actual composition coherence. -/
private theorem freePullback_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (m : ℕ) :
    (Scheme.Modules.pullback g).map (freeModulePullbackIso f m).hom ≫
      (freeModulePullbackIso g m).hom =
    (Scheme.Modules.pullbackComp g f).hom.app (freeModule X m) ≫
      (freeModulePullbackIso (g ≫ f) m).hom :=
  SchemeDescent.freeModuleSheafPullbackIso_comp f g m

/-- Inverse fixed-source form of actual free-coordinate pullback composition. -/
@[reassoc] private theorem freePullback_inv_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (m : ℕ) :
    (freeModulePullbackIso g m).inv ≫
      (Scheme.Modules.pullback g).map (freeModulePullbackIso f m).inv ≫
        (Scheme.Modules.pullbackComp g f).hom.app (freeModule X m) =
      (freeModulePullbackIso (g ≫ f) m).inv :=
  SchemeDescent.freeModuleSheafPullbackIso_inv_comp f g m

/-- Free-coordinate comparisons retain an actual equality of scheme morphisms. -/
@[reassoc] private theorem freePullback_inv_congr {f g : Y ⟶ X} (h : f = g) (m : ℕ) :
    (freeModulePullbackIso f m).inv ≫
      (Scheme.Modules.pullbackCongr h).hom.app (freeModule X m) =
      (freeModulePullbackIso g m).inv := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id]

/-- Free-coordinate comparisons retain both composition and an actual slice triangle. -/
private theorem freePullback_comp_congr {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h) (m : ℕ) :
    (Scheme.Modules.pullback f).map (freeModulePullbackIso g m).hom ≫
      (freeModulePullbackIso f m).hom =
    (Scheme.Modules.pullbackComp f g).hom.app (freeModule Z m) ≫
      (Scheme.Modules.pullbackCongr triangle).hom.app (freeModule Z m) ≫
        (freeModulePullbackIso h m).hom := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
  exact freePullback_comp g f m

/-- The actual identity module-pullback constraint preserves every primitive system map. -/
def pullbackIdIso (X : Scheme.{u}) (A : LinearSystem X Op p q) :
    pullbackSystem (𝟙 X) A ≅ A := by
  let c := Scheme.Modules.pullbackId X
  apply isoMk (fun s => c.app (A.carrier s))
  · intro s
    have natural := c.hom.naturality (A.input s)
    change (Scheme.Modules.pullback (𝟙 X)).map (A.input s) ≫ (c.app (A.carrier s)).hom =
      (c.app (freeModule X (p s))).hom ≫ A.input s at natural
    have coordinate : (freeModulePullbackIso (𝟙 X) (p s)).hom =
      (c.app (freeModule X (p s))).hom := SchemeDescent.freeModuleSheafPullbackIso_id X (p s)
    change ((freeModulePullbackIso (𝟙 X) (p s)).inv ≫
      (Scheme.Modules.pullback (𝟙 X)).map (A.input s)) ≫ (c.app (A.carrier s)).hom = _
    rw [Category.assoc, natural, ← coordinate, Iso.inv_hom_id_assoc]
  · intro s t a
    exact c.hom.naturality (A.operation a)
  · intro s
    have natural := c.hom.naturality (A.observe s)
    change (Scheme.Modules.pullback (𝟙 X)).map (A.observe s) ≫ (c.app (freeModule X (q s))).hom =
      (c.app (A.carrier s)).hom ≫ A.observe s at natural
    have coordinate : (freeModulePullbackIso (𝟙 X) (q s)).hom =
      (c.app (freeModule X (q s))).hom := SchemeDescent.freeModuleSheafPullbackIso_id X (q s)
    change (c.app (A.carrier s)).hom ≫ A.observe s =
      (Scheme.Modules.pullback (𝟙 X)).map (A.observe s) ≫ (freeModulePullbackIso (𝟙 X) (q s)).hom
    rw [coordinate, natural]

/-- The actual pullback composition constraint preserves inputs, operations, and outputs. -/
def pullbackCompIso {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (A : LinearSystem X Op p q) :
    pullbackSystem g (pullbackSystem f A) ≅ pullbackSystem (g ≫ f) A := by
  let G := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  apply isoMk (fun s => c.app (A.carrier s))
  · intro s
    change ((freeModulePullbackIso g (p s)).inv ≫
      G.map ((freeModulePullbackIso f (p s)).inv ≫ (Scheme.Modules.pullback f).map (A.input s))) ≫
        (c.app (A.carrier s)).hom = _
    have natural := c.hom.naturality (A.input s)
    change G.map ((Scheme.Modules.pullback f).map (A.input s)) ≫ (c.app (A.carrier s)).hom =
      (c.app (freeModule X (p s))).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map (A.input s) at natural
    rw [G.map_comp, Category.assoc, Category.assoc, natural]
    have coordinate := congrArg
      (fun z => z ≫ (Scheme.Modules.pullback (g ≫ f)).map (A.input s))
      (freePullback_inv_comp f g (p s))
    simpa only [Category.assoc] using coordinate
  · intro s t a
    exact c.hom.naturality (A.operation a)
  · intro s
    change (c.app (A.carrier s)).hom ≫
      ((Scheme.Modules.pullback (g ≫ f)).map (A.observe s) ≫
        (freeModulePullbackIso (g ≫ f) (q s)).hom) =
      G.map ((Scheme.Modules.pullback f).map (A.observe s) ≫
        (freeModulePullbackIso f (q s)).hom) ≫ (freeModulePullbackIso g (q s)).hom
    have natural := c.hom.naturality (A.observe s)
    change G.map ((Scheme.Modules.pullback f).map (A.observe s)) ≫
        (c.app (freeModule X (q s))).hom =
      (c.app (A.carrier s)).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map (A.observe s) at natural
    have coordinate : G.map (freeModulePullbackIso f (q s)).hom ≫
        (freeModulePullbackIso g (q s)).hom =
      (c.app (freeModule X (q s))).hom ≫ (freeModulePullbackIso (g ≫ f) (q s)).hom :=
        freePullback_comp f g (q s)
    rw [← Category.assoc, ← natural, Category.assoc,
      ← coordinate, G.map_comp, Category.assoc]

/-- A map into a reachable system of the same actual carrier ranks is an isomorphism. -/
theorem Hom.isIso_of_ranks_of_reachable {A B : LinearSystem X Op p q} (f : Hom A B)
    (n : S → ℕ) (hA : HasRanks A n) (hB : HasRanks B n)
    (hreach : ∀ s, Epi (allWordReachMap B s)) : IsIso (C := LinearSystem X Op p q) f := by
  have onSortIso (s : S) : IsIso (f.onSort s) := by
    have composite : Epi (allWordReachMap A s ≫ f.onSort s) := by
      rw [f.allWordReachMap_comm]
      exact hreach s
    letI := composite
    letI : Epi (f.onSort s) := epi_of_epi (allWordReachMap A s) _
    exact isIso_of_epi_of_finiteLocallyFreeOfRank (f.onSort s) (hA s) (hB s)
  letI : ∀ s, IsIso (f.onSort s) := onSortIso
  let e : A ≅ B := isoMk (fun s => asIso (f.onSort s)) f.input_comm f.operation_comm f.observe_comm
  have same : e.hom = f := by apply Hom.ext; intro s; rfl
  rw [← same]
  infer_instance

/-- Carrier evaluation is an actual functor from systems to module sheaves. -/
def carrierFunctor (s : S) : LinearSystem X Op p q ⥤ X.Modules where
  obj A := A.carrier s
  map f := f.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Structure-preserving maps act as their actual carrier map at states and the identity at fixed ports. -/
def Hom.atPort {A B : LinearSystem X Op p q} (f : Hom A B) :
    ∀ a : LinearPort S, sheafAtPort A a ⟶ sheafAtPort B a
  | .state s => f.onSort s
  | .input _ => 𝟙 _
  | .output _ => 𝟙 _

/-- Every written expression intertwines actual structure-preserving maps. -/
@[reassoc] theorem Hom.linearExpression_comm {A B : LinearSystem X Op p q} (f : Hom A B)
    (b : X ⟶ Spec (CommRingCat.of k)) {a c : LinearPort S} (e : LinearExpression k Op a c) :
    evaluateSheafLinearExpression b A e ≫ f.atPort c =
      f.atPort a ≫ evaluateSheafLinearExpression b B e := by
  induction e with
  | zero => simp only [evaluateSheafLinearExpression, zero_comp, comp_zero]
  | id a => simp only [evaluateSheafLinearExpression, Category.id_comp, Category.comp_id]
  | input s =>
    change A.input s ≫ f.onSort s = 𝟙 _ ≫ B.input s
    rw [Category.id_comp, f.input_comm]
  | operation e => exact f.operation_comm e
  | observe s =>
    change A.observe s ≫ 𝟙 _ = f.onSort s ≫ B.observe s
    rw [Category.comp_id, f.observe_comm]
  | add e g ihe ihg =>
    simp only [evaluateSheafLinearExpression, Preadditive.add_comp, Preadditive.comp_add, ihe, ihg]
  | smul r e ihe =>
    simp only [evaluateSheafLinearExpression, Category.assoc]
    rw [ihe, ← Category.assoc, coefficientScalarMap_naturality, Category.assoc]
  | comp e g ihe ihg =>
    simp only [evaluateSheafLinearExpression, Category.assoc]
    rw [ihg, ← Category.assoc, ihe, Category.assoc]

/-- The actual all-word dual observation maps intertwine every structure-preserving carrier map. -/
@[reassoc] theorem Hom.allWordDualObservationMap_comm {A B : LinearSystem X Op p q}
    (f : Hom A B) (s : S) :
    allWordDualObservationMap B s ≫ dualMap (f.onSort s) = allWordDualObservationMap A s := by
  apply Sigma.hom_ext
  intro w
  simp only [allWordDualObservationMap, Sigma.ι_desc_assoc, Sigma.ι_desc]
  rw [← dualMap_comp]
  congr 1
  rw [← Category.assoc, ← f.evaluate_comm, Category.assoc, f.observe_comm]

/-- Actual sheaf isomorphisms induce contravariant isomorphisms of the actual Hom duals. -/
private def carrierDualIso {M N : X.Modules} (e : M ≅ N) : dualModule N ≅ dualModule M where
  hom := dualMap e.hom
  inv := dualMap e.inv
  hom_inv_id := by rw [← dualMap_comp, e.inv_hom_id, dualMap_id]
  inv_hom_id := by rw [← dualMap_comp, e.hom_inv_id, dualMap_id]

/-- Actual system isomorphisms preserve the two all-word minimality surjections. -/
theorem isMinimal_of_iso {A B : LinearSystem X Op p q} (e : A ≅ B) (h : IsMinimal A) : IsMinimal B := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · letI := h.1 s
    letI : IsIso (e.hom.onSort s) := (carrierFunctor s).map_isIso e.hom
    rw [← e.hom.allWordReachMap_comm]
    infer_instance
  · let d := carrierDualIso ((carrierFunctor s).mapIso e)
    letI : IsIso (dualMap (e.hom.onSort s)) := show IsIso d.hom from inferInstance
    have composite : Epi (allWordDualObservationMap B s ≫ dualMap (e.hom.onSort s)) := by
      rw [e.hom.allWordDualObservationMap_comm]
      exact h.2 s
    exact (epi_comp_iff_of_isIso _ _).mp composite

/-- Written Laws are preserved by actual structure-preserving system isomorphisms. -/
theorem satisfiesLinearLaws_of_iso {A B : LinearSystem X Op p q}
    (P : LinearLawPresentation k Op) (b : X ⟶ Spec (CommRingCat.of k))
    (e : A ≅ B) (h : SatisfiesLinearLaws P b A) : SatisfiesLinearLaws P b B := by
  rw [satisfiesLinearLaws_iff_sheaf] at h ⊢
  intro i
  have atPortIso (a : LinearPort S) : IsIso (e.hom.atPort a) := by
    cases a with
    | state s => exact (carrierFunctor s).map_isIso e.hom
    | input s => exact inferInstanceAs (IsIso (𝟙 (freeModule X (p s))))
    | output s => exact inferInstanceAs (IsIso (𝟙 (freeModule X (q s))))
  letI := atPortIso (P.law i).source
  apply (cancel_epi (e.hom.atPort (P.law i).source)).1
  rw [← e.hom.linearExpression_comm, ← e.hom.linearExpression_comm, h i]

/-- Transporting actual carrier objects conjugates all primitive maps. -/
def transportCarriers (A : LinearSystem X Op p q) {E : S → X.Modules}
    (e : ∀ s, E s ≅ A.carrier s) : LinearSystem X Op p q where
  carrier := E
  input s := A.input s ≫ (e s).inv
  operation a := (e _).hom ≫ A.operation a ≫ (e _).inv
  observe s := (e s).hom ≫ A.observe s

/-- Carrier transport gives an actual structure-preserving isomorphism. -/
def transportCarriersIso (A : LinearSystem X Op p q) {E : S → X.Modules}
    (e : ∀ s, E s ≅ A.carrier s) : transportCarriers A e ≅ A := by
  apply isoMk e
  · intro s
    simp only [transportCarriers, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro s t a
    simp only [transportCarriers, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro s
    rfl

/-- Actual scheme pullback acts on every structure-preserving carrier map. -/
def pullbackFunctor (f : Y ⟶ X) : LinearSystem X Op p q ⥤ LinearSystem Y Op p q where
  obj := pullbackSystem f
  map {A B} g := {
    onSort := fun s => (Scheme.Modules.pullback f).map (g.onSort s)
    input_comm := by
      intro s
      change ((freeModulePullbackIso f (p s)).inv ≫
        (Scheme.Modules.pullback f).map (A.input s)) ≫
        (Scheme.Modules.pullback f).map (g.onSort s) = _
      rw [Category.assoc, ← Functor.map_comp, g.input_comm]
      rfl
    operation_comm := by
      intro s t e
      change (Scheme.Modules.pullback f).map (A.operation e) ≫
        (Scheme.Modules.pullback f).map (g.onSort t) =
        (Scheme.Modules.pullback f).map (g.onSort s) ≫
          (Scheme.Modules.pullback f).map (B.operation e)
      rw [← Functor.map_comp, ← Functor.map_comp, g.operation_comm]
    observe_comm := by
      intro s
      change (Scheme.Modules.pullback f).map (g.onSort s) ≫
        ((Scheme.Modules.pullback f).map (B.observe s) ≫
          (freeModulePullbackIso f (q s)).hom) = _
      rw [← Category.assoc, ← Functor.map_comp, g.observe_comm]
      rfl }
  map_id A := by
    apply Hom.ext
    intro s
    exact (Scheme.Modules.pullback f).map_id _
  map_comp g h := by
    apply Hom.ext
    intro s
    exact (Scheme.Modules.pullback f).map_comp _ _

end LinearSystem

/-- Actual fixed-output maps are pulled back with both the composition and slice constraints. -/
theorem fixedOutputMapPullbackOver {Z : Scheme.{u}} {f : Y ⟶ Z} {g : X ⟶ Z}
    (a : Over.mk f ⟶ Over.mk g) (M : Z.Modules) (m : ℕ)
    (r : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj (freeModule Z m)) :
    (Scheme.Modules.pullback a.left).map (r ≫ (freeModulePullbackIso g m).hom) ≫
      (freeModulePullbackIso a.left m).hom =
    (Scheme.Modules.pullbackComp a.left g).hom.app M ≫
      (Scheme.Modules.pullbackCongr (Over.w a)).hom.app M ≫
      homMapPullbackOver a r ≫ (freeModulePullbackIso f m).hom := by
  simp only [homMapPullbackOver, homMapPullback, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  rw [LinearSystem.freePullback_comp_congr a.left g f (Over.w a) m]

/-- A Hom-bundle point with fixed free outputs pulls back its actual tautological maps. -/
theorem moduleHomBundleFixedOutput_universal {I : Type u} (M : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (q : I → ℕ)
    (g : Y ⟶ X)
    (a : Over.mk g ⟶ moduleHomBundle M (fun i => freeModule X (q i)) hM
      (fun i => freeModule_isFiniteLocallyFree X (q i))) (i : I) :
    (Scheme.Modules.pullback a.left).map
      (moduleHomBundleUniversalMap M (fun i => freeModule X (q i)) hM
        (fun i => freeModule_isFiniteLocallyFree X (q i)) i ≫
        (freeModulePullbackIso (moduleHomBundle M (fun i => freeModule X (q i)) hM
          (fun i => freeModule_isFiniteLocallyFree X (q i))).hom (q i)).hom) ≫
      (freeModulePullbackIso a.left (q i)).hom =
    (Scheme.Modules.pullbackComp a.left (moduleHomBundle M (fun i => freeModule X (q i)) hM
      (fun i => freeModule_isFiniteLocallyFree X (q i))).hom).hom.app (M i) ≫
      (Scheme.Modules.pullbackCongr (Over.w a)).hom.app (M i) ≫
      (moduleHomBundleHomEquiv M (fun i => freeModule X (q i)) hM
        (fun i => freeModule_isFiniteLocallyFree X (q i)) g a i ≫ (freeModulePullbackIso g (q i)).hom) := by
  rw [congrFun (moduleHomBundleHomEquiv_universal M (fun i => freeModule X (q i)) hM
    (fun i => freeModule_isFiniteLocallyFree X (q i)) g a) i]
  exact fixedOutputMapPullbackOver a (M i) (q i) _

/-- Additive functors preserve the kernel limit of an actual split epimorphism. -/
private theorem preservesKernelOfSplit {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {M N : C} (π : M ⟶ N) [HasKernel π]
    (r : N ⟶ M) (hr : r ≫ π = 𝟙 N) : PreservesLimit (parallelPair π 0) F := by
  letI : IsSplitEpi π := ⟨⟨⟨r, hr⟩⟩⟩
  let hb := isBilimitBinaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel π)
  letI := preservesBinaryBiproducts_of_preservesBiproducts F
  let hF := isBinaryBilimitOfPreserves F hb
  let hMapped : IsLimit (KernelFork.ofι (F.map (kernel.ι π))
      (by rw [← F.map_comp, kernel.condition, F.map_zero])) :=
    BinaryBicone.isLimitSndKernelFork hF.isLimit
  exact preservesLimit_of_preserves_limit_cone (kernelIsKernel π)
    ((isLimitMapConeForkEquiv' F (kernel.condition π)).symm hMapped)

/-- Additive functors preserve the actual kernel object of a split epimorphism. -/
private def kernelMapIsoOfSplit {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {M N : C} (π : M ⟶ N) [HasKernel π] [HasKernel (F.map π)]
    (r : N ⟶ M) (hr : r ≫ π = 𝟙 N) : F.obj (kernel π) ≅ kernel (F.map π) := by
  letI := preservesKernelOfSplit F π r hr
  exact PreservesKernel.iso F π

/-- Kernel comparison for a composite functor is the composite of the two actual comparisons. -/
private theorem kernelComparison_compFunctors {C D E : Type*}
    [Category C] [Category D] [Category E] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroMorphisms E] [HasKernels C] [HasKernels D] [HasKernels E] (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {M N : C} (π : M ⟶ N) :
    G.map (kernelComparison π F) ≫ kernelComparison (F.map π) G =
      kernelComparison π (F ⋙ G) := by
  apply (cancel_mono (kernel.ι (G.map (F.map π)))).1
  rw [Category.assoc, kernelComparison_comp_ι, ← G.map_comp, kernelComparison_comp_ι]
  exact (kernelComparison_comp_ι π (F ⋙ G)).symm

/-- Preservation of the two actual kernel forks gives preservation for the composite. -/
private theorem preservesKernel_comp {C D E : Type*}
    [Category C] [Category D] [Category E] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroMorphisms E] [HasKernels C] [HasKernels D] [HasKernels E] (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {M N : C} (π : M ⟶ N)
    [PreservesLimit (parallelPair π 0) F] [PreservesLimit (parallelPair (F.map π) 0) G] :
    PreservesLimit (parallelPair π 0) (F ⋙ G) := by
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel π)
  have hMapped := KernelFork.mapIsLimit _ (isLimitOfHasKernelOfPreservesLimit F π) G
  exact (isLimitMapConeForkEquiv' (F ⋙ G) (kernel.condition π)).symm hMapped

/-- If a composite and its last functor preserve the relevant kernels, the mapped first comparison is invertible. -/
private theorem map_kernelComparison_isIso {C D E : Type*}
    [Category C] [Category D] [Category E] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroMorphisms E] [HasKernels C] [HasKernels D] [HasKernels E] (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {M N : C} (π : M ⟶ N)
    [PreservesLimit (parallelPair π 0) (F ⋙ G)] [PreservesLimit (parallelPair (F.map π) 0) G] :
    IsIso (G.map (kernelComparison π F)) := by
  have equal : G.map (kernelComparison π F) =
      kernelComparison π (F ⋙ G) ≫ inv (kernelComparison (F.map π) G) := by
    apply (cancel_mono (kernelComparison (F.map π) G)).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, kernelComparison_compFunctors]
  rw [equal]
  infer_instance

/-- A finite locally free target supplies a genuine section of every actual coefficient epimorphism. -/
private theorem coefficientEpi_hasSection {A : CommRingCat.{u}} {M N : ModuleCat.{u} A}
    (π : M ⟶ N) [Epi π] (hN : CoefficientDescent.FiniteLocallyFree A N) :
    ∃ r : N ⟶ M, r ≫ π = 𝟙 N := by
  letI := hN.projective
  obtain ⟨r, hr⟩ := Module.projective_lifting_property π.hom (LinearMap.id : N →ₗ[A] N)
    ((ModuleCat.epi_iff_surjective π).mp inferInstance)
  refine ⟨ModuleCat.ofHom r, ?_⟩
  apply ModuleCat.hom_ext
  exact hr

/-- The actual categorical kernel of an epimorphism of finite locally free coefficient modules is finite locally free. -/
private theorem coefficientKernel_finiteLocallyFree {A : CommRingCat.{u}} {M N : ModuleCat.{u} A}
    (π : M ⟶ N) [Epi π] (hM : CoefficientDescent.FiniteLocallyFree A M)
    (hN : CoefficientDescent.FiniteLocallyFree A N) :
    CoefficientDescent.FiniteLocallyFree A (kernel π : ModuleCat.{u} A) := by
  obtain ⟨r, hr⟩ := coefficientEpi_hasSection π hN
  letI : IsSplitEpi π := ⟨⟨⟨r, hr⟩⟩⟩
  let b := binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel π)
  letI := hM.finitePresentation
  letI := hM.projective
  have retract : b.fst.hom.comp b.inl.hom = LinearMap.id :=
    congrArg ModuleCat.Hom.hom b.inl_fst
  let projection : M ⟶ kernel π := b.fst
  let inclusion : kernel π ⟶ M := b.inl
  have finite : Module.Finite A (kernel π : ModuleCat.{u} A) :=
    Module.Finite.of_surjective (M := M) projection.hom
      (fun m => ⟨inclusion.hom m, LinearMap.congr_fun retract m⟩)
  have projective : Module.Projective A (kernel π : ModuleCat.{u} A) :=
    Module.Projective.of_split (M := M) inclusion.hom projection.hom retract
  exact CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr ⟨finite, projective⟩

/-- Restriction to an open subscheme preserves actual sheaf kernels, by sectionwise limits. -/
private theorem restrict_preservesKernel (f : Y ⟶ X) [IsOpenImmersion f]
    {M N : X.Modules} (π : M ⟶ N) :
    PreservesLimit (parallelPair π 0) (Scheme.Modules.restrictFunctor f) := by
  let F := Scheme.Modules.restrictFunctor f
  let K := parallelPair π 0
  apply preservesLimit_of_preserves_limit_cone (limit.isLimit K)
  apply isLimitOfReflects (Scheme.Modules.toPresheafOfModules Y)
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro U
  let J := F ⋙ Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.val U
  let G := Scheme.Modules.toPresheafOfModules X ⋙
    PresheafOfModules.evaluation X.ringCatSheaf.val (op (f ''ᵁ U.unop)) ⋙
      ModuleCat.restrictScalars ((f.appIso U.unop).inv.hom)
  have e : G ≅ J := Iso.refl _
  letI : PreservesLimit K J := preservesLimit_of_natIso K e
  exact isLimitOfPreserves J (limit.isLimit K)

/-- On every affine chart an epimorphism onto a finite locally free sheaf admits an actual sheaf section. -/
private theorem sheafEpi_affineHasSection {M N : X.Modules} (π : M ⟶ N) [Epi π]
    (hM : IsQuasiCoherentModule M) (hN : IsFiniteLocallyFreeModule N) (U : X.affineOpens) :
    ∃ r : (Scheme.Modules.restrictFunctor U.property.fromSpec).obj N ⟶
      (Scheme.Modules.restrictFunctor U.property.fromSpec).obj M,
      r ≫ (Scheme.Modules.restrictFunctor U.property.fromSpec).map π = 𝟙 _ := by
  obtain ⟨A, ⟨eA⟩⟩ := hM U
  obtain ⟨B, finiteB, ⟨eB⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hN U
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let T := tilde.functor Γ(X, U.1)
  let c : A ⟶ B := (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).preimage
    (eA.hom ≫ F.map π ≫ eB.inv)
  have hc : T.map c = eA.hom ≫ F.map π ≫ eB.inv :=
    (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).map_preimage _
  have imageEpi : Epi (T.map c) := by rw [hc]; infer_instance
  haveI : Epi c := T.epi_of_epi_map imageEpi
  obtain ⟨r, hr⟩ := coefficientEpi_hasSection c finiteB
  refine ⟨eB.inv ≫ T.map r ≫ eA.hom, ?_⟩
  have recover : F.map π = eA.inv ≫ T.map c ≫ eB.hom := by
    rw [hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [recover]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← T.map_comp_assoc, hr, T.map_id, Category.id_comp, Iso.inv_hom_id]

/-- An actual sheaf epimorphism between finite locally free sheaves has finite locally free kernel. -/
private theorem sheafKernel_finiteLocallyFree {M N : X.Modules} (π : M ⟶ N) [Epi π]
    (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) :
    IsFiniteLocallyFreeModule (kernel π) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  obtain ⟨A, finiteA, ⟨eA⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM U
  obtain ⟨B, finiteB, ⟨eB⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hN U
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let T := tilde.functor Γ(X, U.1)
  letI : PreservesLimit (parallelPair π 0) F := restrict_preservesKernel _ π
  let c : A ⟶ B := (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).preimage
    (eA.hom ≫ F.map π ≫ eB.inv)
  have hc : T.map c = eA.hom ≫ F.map π ≫ eB.inv :=
    (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).map_preimage _
  have imageEpi : Epi (T.map c) := by
    rw [hc]
    infer_instance
  haveI : Epi c := T.epi_of_epi_map imageEpi
  obtain ⟨r, hr⟩ := coefficientEpi_hasSection c finiteB
  refine ⟨kernel c, coefficientKernel_finiteLocallyFree c finiteA finiteB, ⟨?_⟩⟩
  exact kernelMapIsoOfSplit T c r hr ≪≫
    kernel.mapIso (T.map c) (F.map π) eA eB (by rw [hc]; simp only [Category.assoc, Iso.inv_hom_id,
      Category.comp_id]) ≪≫ (PreservesKernel.iso F π).symm

/-- Arbitrary scheme pullback preserves the actual kernel of an epimorphism onto a finite locally free sheaf. -/
private theorem pullback_kernelComparison_isIso (g : Y ⟶ X) {M N : X.Modules}
    (π : M ⟶ N) [Epi π] (hM : IsQuasiCoherentModule M) (hN : IsFiniteLocallyFreeModule N) :
    IsIso (kernelComparison π (Scheme.Modules.pullback g)) := by
  apply moduleMap_isIso_of_affineNeighborhoods
  intro y
  obtain ⟨U, hyU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (g y)))
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (g ⁻¹ᵁ U.1).isOpen
  refine ⟨⟨V, hV⟩, hyV, ?_⟩
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let H := Scheme.Modules.pullback (Spec.map (g.appLE U.1 V inside))
  let L := Scheme.Modules.pullback g
  let R := Scheme.Modules.restrictFunctor hV.fromSpec
  obtain ⟨r, hr⟩ := sheafEpi_affineHasSection π hM hN U
  letI : PreservesLimit (parallelPair π 0) F := restrict_preservesKernel _ π
  letI : PreservesLimit (parallelPair (F.map π) 0) H := preservesKernelOfSplit H (F.map π) r hr
  letI : PreservesLimit (parallelPair π 0) (F ⋙ H) := preservesKernel_comp F H π
  have e : F ⋙ H ≅ L ⋙ R :=
    Functor.isoWhiskerRight (restrictFunctorIsoPullback U.property.fromSpec) H ≪≫
      pullbackComp (Spec.map (g.appLE U.1 V inside)) U.property.fromSpec ≪≫
      pullbackCongr (IsAffineOpen.SpecMap_appLE_fromSpec g U.property hV inside) ≪≫
      (pullbackComp hV.fromSpec g).symm ≪≫
      Functor.isoWhiskerLeft L (restrictFunctorIsoPullback hV.fromSpec).symm
  letI : PreservesLimit (parallelPair π 0) (L ⋙ R) := preservesLimit_of_natIso _ e
  letI : PreservesLimit (parallelPair (L.map π) 0) R := restrict_preservesKernel _ _
  exact map_kernelComparison_isIso L R π

/-- Right-exact pullback transports the actual cokernel presentation of a sheaf epimorphism. -/
private def pullbackEpiDesc (f : Y ⟶ X) {M N P : X.Modules} (π : M ⟶ N) [Epi π]
    (v : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj P)
    (h : (Scheme.Modules.pullback f).map (kernel.ι π) ≫ v = 0) :
    (Scheme.Modules.pullback f).obj N ⟶ (Scheme.Modules.pullback f).obj P :=
  (CokernelCofork.mapIsColimit _
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)) (Scheme.Modules.pullback f)).desc
      (CokernelCofork.ofπ v h)

/-- The transported cokernel satisfies its defining actual composite equation. -/
private theorem pullbackEpiDesc_comp (f : Y ⟶ X) {M N P : X.Modules} (π : M ⟶ N) [Epi π]
    (v : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj P)
    (h : (Scheme.Modules.pullback f).map (kernel.ι π) ≫ v = 0) :
    (Scheme.Modules.pullback f).map π ≫ pullbackEpiDesc f π v h = v :=
  Cofork.IsColimit.π_desc (CokernelCofork.mapIsColimit _
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)) (Scheme.Modules.pullback f))

/-- The inverse-image functor of opens is final through the terminal whole-scheme open. -/
private instance geometryOpensMapFinal (f : Y ⟶ X) : (TopologicalSpace.Opens.map f.base).Final := by
  let F := TopologicalSpace.Opens.map f.base
  let G := Functor.fromPUnit.{0} (⊤ : X.Opens)
  letI : G.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  let e : G ⋙ F ≅ Functor.fromPUnit.{0} (⊤ : Y.Opens) :=
    NatIso.ofComponents (fun _ => eqToIso (by rfl))
  letI : (G ⋙ F).Final := (Functor.final_natIso_iff e).mpr inferInstance
  exact Functor.final_of_final_comp G F

/-- Named-coordinate pullback retains each actual coordinate inclusion. -/
@[reassoc] theorem coordinateSheafPullbackIso_ι (f : Y ⟶ X) (J : Type u) (j : J) :
    (Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf) j) ≫
      (coordinateSheafPullbackIso f J).hom =
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫
      SheafOfModules.ιFree (R := Y.ringCatSheaf) j :=
  SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom j

/-- Rank-one free-coordinate coherence determines the actual structure-module pullback coherence. -/
private theorem geometryUnitPullback_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) :
    (Scheme.Modules.pullback g).map (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) ≫
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom =
    (Scheme.Modules.pullbackComp g f).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
      SheafOfModules.pullbackObjUnitToUnit (g ≫ f).toRingCatSheafHom := by
  exact SchemeDescent.freeUnitPullback_comp f g

/-- Actual named-coordinate pullback comparisons satisfy their canonical composition constraint. -/
theorem coordinateSheafPullbackIso_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (J : Type u) :
    (Scheme.Modules.pullback g).map (coordinateSheafPullbackIso f J).hom ≫
      (coordinateSheafPullbackIso g J).hom =
    (Scheme.Modules.pullbackComp g f).hom.app (coordinateSheaf X J) ≫
      (coordinateSheafPullbackIso (g ≫ f) J).hom := by
  let G := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit G _ _
      (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback f) _ _
        (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) J)))
  intro j
  change G.map ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf) j)) ≫
      G.map (coordinateSheafPullbackIso f J).hom ≫ (coordinateSheafPullbackIso g J).hom =
    G.map ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf) j)) ≫
      (c.app (coordinateSheaf X J)).hom ≫ (coordinateSheafPullbackIso (g ≫ f) J).hom
  rw [← G.map_comp_assoc, coordinateSheafPullbackIso_ι, G.map_comp, Category.assoc,
    coordinateSheafPullbackIso_ι]
  have natural := c.hom.naturality (SheafOfModules.ιFree (R := X.ringCatSheaf) j)
  change G.map ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree (R := X.ringCatSheaf) j)) ≫
      (c.app (coordinateSheaf X J)).hom =
    (c.app (SheafOfModules.unit X.ringCatSheaf)).hom ≫
      (Scheme.Modules.pullback (g ≫ f)).map (SheafOfModules.ιFree (R := X.ringCatSheaf) j) at natural
  conv_rhs => rw [← Category.assoc, natural, Category.assoc, coordinateSheafPullbackIso_ι]
  have unit := geometryUnitPullback_comp f g
  change G.map (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) ≫
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom =
    (c.app (SheafOfModules.unit X.ringCatSheaf)).hom ≫
      SheafOfModules.pullbackObjUnitToUnit (g ≫ f).toRingCatSheafHom at unit
  rw [← Category.assoc, unit, Category.assoc]

/-- Inverse-source form of actual named-coordinate composition coherence. -/
@[reassoc] theorem coordinateSheafPullbackIso_inv_comp {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (J : Type u) :
    (coordinateSheafPullbackIso g J).inv ≫
      (Scheme.Modules.pullback g).map (coordinateSheafPullbackIso f J).inv ≫
        (Scheme.Modules.pullbackComp g f).hom.app (coordinateSheaf X J) =
      (coordinateSheafPullbackIso (g ≫ f) J).inv := by
  apply (cancel_mono (coordinateSheafPullbackIso (g ≫ f) J).hom).1
  simp only [Category.assoc, Iso.inv_hom_id]
  rw [← coordinateSheafPullbackIso_comp]
  rw [← (Scheme.Modules.pullback g).map_comp_assoc]
  simp only [Iso.inv_hom_id]
  rw [(Scheme.Modules.pullback g).map_id, Category.id_comp, Iso.inv_hom_id]

/-- Equality of the actual scheme morphisms identifies their canonical named-coordinate comparisons. -/
@[reassoc] theorem coordinateSheafPullbackIso_congr {f g : Y ⟶ X} (h : f = g) (J : Type u) :
    (Scheme.Modules.pullbackCongr h).hom.app (coordinateSheaf X J) ≫
      (coordinateSheafPullbackIso g J).hom = (coordinateSheafPullbackIso f J).hom := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

/-- Pull back an actual named-coordinate map using the canonical source comparison. -/
def coordinateMapPullback (f : Y ⟶ X) {J : Type u} {Q : X.Modules}
    (q : coordinateSheaf X J ⟶ Q) : coordinateSheaf Y J ⟶ (Scheme.Modules.pullback f).obj Q :=
  (coordinateSheafPullbackIso f J).inv ≫ (Scheme.Modules.pullback f).map q

/-- Actual named-coordinate map pullback respects the module-pullback composition constraint. -/
@[reassoc] theorem coordinateMapPullback_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {J : Type u} {Q : X.Modules} (q : coordinateSheaf X J ⟶ Q) :
    coordinateMapPullback g (coordinateMapPullback f q) ≫
      (Scheme.Modules.pullbackComp g f).hom.app Q = coordinateMapPullback (g ≫ f) q := by
  let G := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  have natural := c.hom.naturality q
  change G.map ((Scheme.Modules.pullback f).map q) ≫ (c.app Q).hom =
    (c.app (coordinateSheaf X J)).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map q at natural
  change ((coordinateSheafPullbackIso g J).inv ≫
      G.map ((coordinateSheafPullbackIso f J).inv ≫ (Scheme.Modules.pullback f).map q)) ≫
      (c.app Q).hom = _
  rw [G.map_comp, Category.assoc, Category.assoc, natural]
  have coordinate := congrArg
    (fun z => z ≫ (Scheme.Modules.pullback (g ≫ f)).map q)
    (coordinateSheafPullbackIso_inv_comp f g J)
  simpa only [Category.assoc] using coordinate

/-- Equality of actual base morphisms preserves the actual pulled coordinate map. -/
@[reassoc] theorem coordinateMapPullback_congr {f g : Y ⟶ X} (h : f = g)
    {J : Type u} {Q : X.Modules} (q : coordinateSheaf X J ⟶ Q) :
    coordinateMapPullback f q ≫ (Scheme.Modules.pullbackCongr h).hom.app Q =
      coordinateMapPullback g q := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- The word coproduct is the free sheaf on its actual named input coordinates. -/
def inputCoordinateSheafIso (X : Scheme.{u}) (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ) :
    boundedInputModule X Op p s d ≅ coordinateSheaf X (MinimalRing.InputCoordinate (Op := Op) p s d) := by
  let e : (Σ w : ShortInputWord Op s d, ULift.{u} (Fin (p w.1.1))) ≃
      MinimalRing.InputCoordinate (Op := Op) p s d :=
    { toFun := fun a => ⟨a.1, a.2.down⟩
      invFun := fun a => ⟨a.1, ⟨a.2⟩⟩
      left_inv := by intro a; cases a; rfl
      right_inv := by intro a; rfl }
  exact sigmaSigmaIso _ (fun _ _ => SheafOfModules.unit X.ringCatSheaf) ≪≫
    Sigma.whiskerEquiv (f := fun _ => SheafOfModules.unit X.ringCatSheaf)
      (g := fun _ => SheafOfModules.unit X.ringCatSheaf) e (fun _ => Iso.refl _)

/-- Flattening the word coproduct retains its actual named basis coordinate. -/
@[reassoc] theorem inputCoordinateSheafIso_ι (X : Scheme.{u}) (Op : S → S → Type u)
    (p : S → ℕ) (s : S) (d : ℕ) (w : ShortInputWord Op s d) (i : ULift.{u} (Fin (p w.1.1))) :
    SheafOfModules.ιFree (R := X.ringCatSheaf) i ≫
      Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w ≫
        (inputCoordinateSheafIso X Op p s d).hom =
      SheafOfModules.ιFree (R := X.ringCatSheaf)
        (⟨w, i.down⟩ : MinimalRing.InputCoordinate (Op := Op) p s d) := by
  simp only [inputCoordinateSheafIso, Iso.trans_hom, sigmaSigmaIso_hom,
    Sigma.whiskerEquiv_hom, Sigma.ι_desc_assoc, SheafOfModules.ιFree,
    Sigma.ι_comp_map', Iso.refl_inv, Category.id_comp]
  rfl

/-- Arbitrary pullback preserves the actual bounded input-word coproduct and its coordinates. -/
def boundedInputModulePullbackIso (f : Y ⟶ X) (Op : S → S → Type u)
    (p : S → ℕ) (s : S) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (boundedInputModule X Op p s d) ≅ boundedInputModule Y Op p s d :=
  (asIso (sigmaComparison (Scheme.Modules.pullback f)
    (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)))).symm ≪≫
      Sigma.mapIso (fun w : ShortInputWord Op s d => freeModulePullbackIso f (p w.1.1))

/-- The pullback comparison retains each actual input-word summand. -/
@[reassoc] theorem boundedInputModulePullbackIso_inv_ι (f : Y ⟶ X)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ)
    (w : ShortInputWord Op s d) :
    Sigma.ι (fun w : ShortInputWord Op s d => freeModule Y (p w.1.1)) w ≫
      (boundedInputModulePullbackIso f Op p s d).inv =
    (freeModulePullbackIso f (p w.1.1)).inv ≫
      (Scheme.Modules.pullback f).map
        (Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w) := by
  change Sigma.ι (fun w : ShortInputWord Op s d => freeModule Y (p w.1.1)) w ≫
    (Limits.Sigma.map (fun w : ShortInputWord Op s d => (freeModulePullbackIso f (p w.1.1)).inv) ≫
      sigmaComparison (Scheme.Modules.pullback f)
        (fun w : ShortInputWord Op s d => freeModule X (p w.1.1))) = _
  rw [Sigma.ι_map_assoc, ι_comp_sigmaComparison]

/-- The direct pullback comparison retains each actual word summand. -/
@[reassoc] theorem boundedInputModulePullbackIso_ι (f : Y ⟶ X)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ) (w : ShortInputWord Op s d) :
    (Scheme.Modules.pullback f).map
      (Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w) ≫
        (boundedInputModulePullbackIso f Op p s d).hom =
    (freeModulePullbackIso f (p w.1.1)).hom ≫
      Sigma.ι (fun w : ShortInputWord Op s d => freeModule Y (p w.1.1)) w := by
  apply (cancel_mono (boundedInputModulePullbackIso f Op p s d).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    boundedInputModulePullbackIso_inv_ι, Iso.hom_inv_id_assoc]

/-- The flattening of actual word coordinates is compatible with arbitrary actual pullback. -/
theorem inputCoordinateSheafIso_pullback (f : Y ⟶ X) (Op : S → S → Type u)
    (p : S → ℕ) (s : S) (d : ℕ) :
    (Scheme.Modules.pullback f).map (inputCoordinateSheafIso X Op p s d).hom ≫
      (coordinateSheafPullbackIso f (MinimalRing.InputCoordinate (Op := Op) p s d)).hom =
    (boundedInputModulePullbackIso f Op p s d).hom ≫ (inputCoordinateSheafIso Y Op p s d).hom := by
  let F := Scheme.Modules.pullback f
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit F _ _
      (coproductIsCoproduct (fun w : ShortInputWord Op s d => freeModule X (p w.1.1))))
  intro w
  change F.map (Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w) ≫ _ = _
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit F _ _
      (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{u} (Fin (p w.1.1)))))
  intro i
  change F.map (SheafOfModules.ιFree (R := X.ringCatSheaf) i) ≫
      F.map (Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w) ≫
      F.map (inputCoordinateSheafIso X Op p s d).hom ≫
      (coordinateSheafPullbackIso f (MinimalRing.InputCoordinate (Op := Op) p s d)).hom =
    F.map (SheafOfModules.ιFree (R := X.ringCatSheaf) i) ≫
      F.map (Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w) ≫
      (boundedInputModulePullbackIso f Op p s d).hom ≫ (inputCoordinateSheafIso Y Op p s d).hom
  rw [← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, inputCoordinateSheafIso_ι,
    coordinateSheafPullbackIso_ι]
  rw [boundedInputModulePullbackIso_ι_assoc]
  have freeCoordinate : F.map (SheafOfModules.ιFree (R := X.ringCatSheaf) i) ≫
      (freeModulePullbackIso f (p w.1.1)).hom =
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫
      SheafOfModules.ιFree (R := Y.ringCatSheaf) i :=
    coordinateSheafPullbackIso_ι f (ULift.{u} (Fin (p w.1.1))) i
  rw [← Category.assoc, freeCoordinate, Category.assoc, inputCoordinateSheafIso_ι]

/-- The inverse-source flattening comparison retains the actual pulled word quotient. -/
@[reassoc] theorem inputCoordinateSheafIso_pullback_inv (f : Y ⟶ X) (Op : S → S → Type u)
    (p : S → ℕ) (s : S) (d : ℕ) :
    (boundedInputModulePullbackIso f Op p s d).inv ≫
      (Scheme.Modules.pullback f).map (inputCoordinateSheafIso X Op p s d).hom =
    (inputCoordinateSheafIso Y Op p s d).hom ≫
      (coordinateSheafPullbackIso f (MinimalRing.InputCoordinate (Op := Op) p s d)).inv := by
  apply (cancel_mono (coordinateSheafPullbackIso f (MinimalRing.InputCoordinate (Op := Op) p s d)).hom).1
  rw [Category.assoc, inputCoordinateSheafIso_pullback, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual word-summand pullback comparisons satisfy canonical composition. -/
theorem boundedInputModulePullbackIso_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ) :
    (Scheme.Modules.pullback g).map (boundedInputModulePullbackIso f Op p s d).hom ≫
      (boundedInputModulePullbackIso g Op p s d).hom =
    (Scheme.Modules.pullbackComp g f).hom.app (boundedInputModule X Op p s d) ≫
      (boundedInputModulePullbackIso (g ≫ f) Op p s d).hom := by
  let G := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit G _ _
      (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback f) _ _
        (coproductIsCoproduct (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)))))
  intro w
  let ix := Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1)) w
  change G.map ((Scheme.Modules.pullback f).map ix) ≫
      G.map (boundedInputModulePullbackIso f Op p s d).hom ≫
        (boundedInputModulePullbackIso g Op p s d).hom =
    G.map ((Scheme.Modules.pullback f).map ix) ≫ (c.app (boundedInputModule X Op p s d)).hom ≫
      (boundedInputModulePullbackIso (g ≫ f) Op p s d).hom
  rw [← G.map_comp_assoc, boundedInputModulePullbackIso_ι, G.map_comp, Category.assoc,
    boundedInputModulePullbackIso_ι]
  have natural := c.hom.naturality ix
  change G.map ((Scheme.Modules.pullback f).map ix) ≫ (c.app (boundedInputModule X Op p s d)).hom =
    (c.app (freeModule X (p w.1.1))).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map ix at natural
  conv_rhs => rw [← Category.assoc, natural, Category.assoc, boundedInputModulePullbackIso_ι]
  have coordinate : G.map (freeModulePullbackIso f (p w.1.1)).hom ≫
      (freeModulePullbackIso g (p w.1.1)).hom =
    (c.app (freeModule X (p w.1.1))).hom ≫ (freeModulePullbackIso (g ≫ f) (p w.1.1)).hom :=
    LinearSystem.freePullback_comp f g (p w.1.1)
  rw [← Category.assoc, coordinate, Category.assoc]

/-- Inverse-source form of the actual bounded-word pullback composition. -/
@[reassoc] theorem boundedInputModulePullbackIso_inv_comp {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ) :
    (boundedInputModulePullbackIso g Op p s d).inv ≫
      (Scheme.Modules.pullback g).map (boundedInputModulePullbackIso f Op p s d).inv ≫
        (Scheme.Modules.pullbackComp g f).hom.app (boundedInputModule X Op p s d) =
      (boundedInputModulePullbackIso (g ≫ f) Op p s d).inv := by
  apply (cancel_mono (boundedInputModulePullbackIso (g ≫ f) Op p s d).hom).1
  simp only [Category.assoc, Iso.inv_hom_id]
  rw [← boundedInputModulePullbackIso_comp, ← (Scheme.Modules.pullback g).map_comp_assoc]
  simp only [Iso.inv_hom_id]
  rw [(Scheme.Modules.pullback g).map_id, Category.id_comp, Iso.inv_hom_id]

/-- Pull back an actual word-source map through its canonical word-source comparison. -/
def boundedInputMapPullback (f : Y ⟶ X) (Op : S → S → Type u)
    (p : S → ℕ) (s : S) (d : ℕ) {Q : X.Modules} (q : boundedInputModule X Op p s d ⟶ Q) :
    boundedInputModule Y Op p s d ⟶ (Scheme.Modules.pullback f).obj Q :=
  (boundedInputModulePullbackIso f Op p s d).inv ≫ (Scheme.Modules.pullback f).map q

/-- Actual word-source map pullback respects the module-pullback composition constraint. -/
@[reassoc] theorem boundedInputMapPullback_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ)
    {Q : X.Modules} (q : boundedInputModule X Op p s d ⟶ Q) :
    boundedInputMapPullback g Op p s d (boundedInputMapPullback f Op p s d q) ≫
      (Scheme.Modules.pullbackComp g f).hom.app Q = boundedInputMapPullback (g ≫ f) Op p s d q := by
  let G := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  have natural := c.hom.naturality q
  change G.map ((Scheme.Modules.pullback f).map q) ≫ (c.app Q).hom =
    (c.app (boundedInputModule X Op p s d)).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map q at natural
  change ((boundedInputModulePullbackIso g Op p s d).inv ≫
      G.map ((boundedInputModulePullbackIso f Op p s d).inv ≫ (Scheme.Modules.pullback f).map q)) ≫
      (c.app Q).hom = _
  rw [G.map_comp, Category.assoc, Category.assoc, natural]
  have coordinate := congrArg (fun z => z ≫ (Scheme.Modules.pullback (g ≫ f)).map q)
    (boundedInputModulePullbackIso_inv_comp f g Op p s d)
  simpa only [Category.assoc] using coordinate

/-- Equal actual base morphisms give the same actual pulled word-source map. -/
@[reassoc] theorem boundedInputMapPullback_congr {f g : Y ⟶ X} (h : f = g)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ)
    {Q : X.Modules} (q : boundedInputModule X Op p s d ⟶ Q) :
    boundedInputMapPullback f Op p s d q ≫ (Scheme.Modules.pullbackCongr h).hom.app Q =
      boundedInputMapPullback g Op p s d q := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- The actual carrier comparison along a factored scheme morphism, with its equality retained. -/
def modulePullbackFactorIso {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    (Q : Z.Modules) {M : Y.Modules} (e : (Scheme.Modules.pullback h).obj Q ≅ M) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj Q) ≅ M :=
  (Scheme.Modules.pullbackComp f g).app Q ≪≫
    (Scheme.Modules.pullbackCongr triangle).app Q ≪≫ e

/-- An actual operation intertwining is transported through a factored scheme pullback. -/
theorem modulePullbackFactorIso_comm {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    {Q Q' : Z.Modules} {M M' : Y.Modules} (r : Q ⟶ Q') (v : M ⟶ M')
    (e : (Scheme.Modules.pullback h).obj Q ≅ M) (e' : (Scheme.Modules.pullback h).obj Q' ≅ M')
    (he : (Scheme.Modules.pullback h).map r ≫ e'.hom = e.hom ≫ v) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map r) ≫
      (modulePullbackFactorIso f g h triangle Q' e').hom =
      (modulePullbackFactorIso f g h triangle Q e).hom ≫ v := by
  let c := Scheme.Modules.pullbackComp f g
  let d := Scheme.Modules.pullbackCongr triangle
  have hc := c.hom.naturality r
  have hd := d.hom.naturality r
  change (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map r) ≫ c.hom.app Q' =
    c.hom.app Q ≫ (Scheme.Modules.pullback (f ≫ g)).map r at hc
  change (Scheme.Modules.pullback (f ≫ g)).map r ≫ d.hom.app Q' =
    d.hom.app Q ≫ (Scheme.Modules.pullback h).map r at hd
  change (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map r) ≫
    c.hom.app Q' ≫ d.hom.app Q' ≫ e'.hom = (c.hom.app Q ≫ d.hom.app Q ≫ e.hom) ≫ v
  rw [reassoc_of% hc, reassoc_of% hd, he, Category.assoc, Category.assoc]

/-- An actual input comparison is transported through a factored scheme pullback. -/
theorem fixedInputMapPullback_factor {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    (m : ℕ) {Q : Z.Modules} {M : Y.Modules} (r : freeModule Z m ⟶ Q)
    (e : (Scheme.Modules.pullback h).obj Q ≅ M) :
    (freeModulePullbackIso f m).inv ≫
      (Scheme.Modules.pullback f).map ((freeModulePullbackIso g m).inv ≫ (Scheme.Modules.pullback g).map r) ≫
      (modulePullbackFactorIso f g h triangle Q e).hom =
    (freeModulePullbackIso h m).inv ≫ (Scheme.Modules.pullback h).map r ≫ e.hom := by
  let c := Scheme.Modules.pullbackComp f g
  let d := Scheme.Modules.pullbackCongr triangle
  have hc := c.hom.naturality r
  have hd := d.hom.naturality r
  change (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map r) ≫ c.hom.app Q =
    c.hom.app (freeModule Z m) ≫ (Scheme.Modules.pullback (f ≫ g)).map r at hc
  change (Scheme.Modules.pullback (f ≫ g)).map r ≫ d.hom.app Q =
    d.hom.app (freeModule Z m) ≫ (Scheme.Modules.pullback h).map r at hd
  change (freeModulePullbackIso f m).inv ≫
    (Scheme.Modules.pullback f).map ((freeModulePullbackIso g m).inv ≫ (Scheme.Modules.pullback g).map r) ≫
    c.hom.app Q ≫ d.hom.app Q ≫ e.hom = _
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hc, LinearSystem.freePullback_inv_comp_assoc,
    reassoc_of% hd, LinearSystem.freePullback_inv_congr_assoc]

/-- Abstract composition and equality constraints for a pulled word-source map. -/
theorem boundedInputMapPullback_comp_congr {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ)
    {Q : Z.Modules} {M : Y.Modules} (q : boundedInputModule Z Op p s d ⟶ Q)
    (e : (Scheme.Modules.pullback h).obj Q ≅ M) :
    boundedInputMapPullback f Op p s d (boundedInputMapPullback g Op p s d q) ≫
      (modulePullbackFactorIso f g h triangle Q e).hom =
      boundedInputMapPullback h Op p s d q ≫ e.hom := by
  change boundedInputMapPullback f Op p s d (boundedInputMapPullback g Op p s d q) ≫
    (Scheme.Modules.pullbackComp f g).hom.app Q ≫ (Scheme.Modules.pullbackCongr triangle).hom.app Q ≫ e.hom = _
  rw [boundedInputMapPullback_comp_assoc, boundedInputMapPullback_congr_assoc]

/-- Abstract coordinate flattening commutes with a factored quotient pullback. -/
theorem inputCoordinateProjection_pullback_comp {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ)
    {Q : Z.Modules} {M : Y.Modules}
    (q : coordinateSheaf Z (MinimalRing.InputCoordinate (Op := Op) p s d) ⟶ Q)
    (e : (Scheme.Modules.pullback h).obj Q ≅ M) :
    boundedInputMapPullback f Op p s d
      ((inputCoordinateSheafIso X Op p s d).hom ≫ coordinateMapPullback g q) ≫
      (modulePullbackFactorIso f g h triangle Q e).hom =
      (inputCoordinateSheafIso Y Op p s d).hom ≫ coordinateMapPullback h q ≫ e.hom := by
  change (boundedInputModulePullbackIso f Op p s d).inv ≫
    (Scheme.Modules.pullback f).map ((inputCoordinateSheafIso X Op p s d).hom ≫ coordinateMapPullback g q) ≫
      (Scheme.Modules.pullbackComp f g).hom.app Q ≫
      (Scheme.Modules.pullbackCongr triangle).hom.app Q ≫ e.hom = _
  rw [Functor.map_comp, Category.assoc, inputCoordinateSheafIso_pullback_inv_assoc]
  change (inputCoordinateSheafIso Y Op p s d).hom ≫
    coordinateMapPullback f (coordinateMapPullback g q) ≫ (Scheme.Modules.pullbackComp f g).hom.app Q ≫
      (Scheme.Modules.pullbackCongr triangle).hom.app Q ≫ e.hom = _
  rw [coordinateMapPullback_comp_assoc, coordinateMapPullback_congr_assoc]

/-- Abstract transport of an established actual word-source comparison. -/
theorem boundedInputMapPullback_comp_congr_eq {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ)
    {Q : Z.Modules} {M : Y.Modules} (q : boundedInputModule Z Op p s d ⟶ Q)
    (e : (Scheme.Modules.pullback h).obj Q ≅ M) (r : boundedInputModule Y Op p s d ⟶ M)
    (he : boundedInputMapPullback h Op p s d q ≫ e.hom = r) :
    boundedInputMapPullback f Op p s d (boundedInputMapPullback g Op p s d q) ≫
      (modulePullbackFactorIso f g h triangle Q e).hom = r :=
  (boundedInputMapPullback_comp_congr f g h triangle Op p s d q e).trans he

/-- Abstract transport of a coordinate quotient that recovers an actual reach map. -/
theorem inputCoordinateProjection_pullback_comp_eq {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ)
    {Q : Z.Modules} {M : Y.Modules}
    (q : coordinateSheaf Z (MinimalRing.InputCoordinate (Op := Op) p s d) ⟶ Q)
    (e : (Scheme.Modules.pullback h).obj Q ≅ M) (r : boundedInputModule Y Op p s d ⟶ M)
    (he : coordinateMapPullback h q ≫ e.hom = (inputCoordinateSheafIso Y Op p s d).inv ≫ r) :
    boundedInputMapPullback f Op p s d
      ((inputCoordinateSheafIso X Op p s d).hom ≫ coordinateMapPullback g q) ≫
      (modulePullbackFactorIso f g h triangle Q e).hom = r := by
  rw [inputCoordinateProjection_pullback_comp, he]
  exact Iso.hom_inv_id_assoc _ _

/-- The actual finite-word reachability map commutes with arbitrary scheme pullback. -/
theorem boundedWordReachMap_pullback (f : Y ⟶ X) (A : LinearSystem X Op p q)
    (s : S) (d : ℕ) :
    boundedWordReachMap (pullbackSystem f A) s d =
      (boundedInputModulePullbackIso f Op p s d).inv ≫
        (Scheme.Modules.pullback f).map (boundedWordReachMap A s d) := by
  apply Sigma.hom_ext
  intro w
  rw [boundedInputModulePullbackIso_inv_ι_assoc, ← Functor.map_comp]
  simp only [ι_boundedWordReachMap, evaluate_pullbackSystem, Functor.map_comp]
  change ((freeModulePullbackIso f (p w.1.1)).inv ≫
      (Scheme.Modules.pullback f).map (A.input w.1.1)) ≫
      (Scheme.Modules.pullback f).map (evaluate A w.1.2) = _
  exact Category.assoc _ _ _

/-- Word-bound inclusions commute with the actual pullback comparisons. -/
@[reassoc] theorem boundedInputInclusion_pullback (f : Y ⟶ X) (Op : S → S → Type u)
    (p : S → ℕ) (s : S) {m n : ℕ} (h : m ≤ n) :
    boundedInputInclusion Y Op p s h ≫ (boundedInputModulePullbackIso f Op p s n).inv =
      (boundedInputModulePullbackIso f Op p s m).inv ≫
        (Scheme.Modules.pullback f).map (boundedInputInclusion X Op p s h) := by
  apply Sigma.hom_ext
  intro w
  simp only [boundedInputInclusion, Sigma.ι_desc_assoc,
    boundedInputModulePullbackIso_inv_ι, boundedInputModulePullbackIso_inv_ι_assoc,
    ← Functor.map_comp, Sigma.ι_desc]
  rfl

/-- Restricting word bounds commutes with the actual pulled word-source map. -/
theorem boundedInputMapPullback_inclusion (f : Y ⟶ X) (Op : S → S → Type u)
    (p : S → ℕ) (s : S) {m n : ℕ} (h : m ≤ n)
    {Q : X.Modules} (r : boundedInputModule X Op p s n ⟶ Q) :
    boundedInputMapPullback f Op p s m (boundedInputInclusion X Op p s h ≫ r) =
      boundedInputInclusion Y Op p s h ≫ boundedInputMapPullback f Op p s n r := by
  dsimp only [boundedInputMapPullback]
  rw [Functor.map_comp, ← Category.assoc, ← boundedInputInclusion_pullback, Category.assoc]

/-- An actual long-word quotient comparison restricts to every smaller word bound. -/
theorem boundedReachComparison_restrict (f : Y ⟶ X) (A : LinearSystem Y Op p q)
    (s : S) {m n : ℕ} (h : m ≤ n) {Q : X.Modules}
    (r : boundedInputModule X Op p s n ⟶ Q)
    (e : (Scheme.Modules.pullback f).obj Q ≅ A.carrier s)
    (he : boundedInputMapPullback f Op p s n r ≫ e.hom = boundedWordReachMap A s n) :
    boundedInputMapPullback f Op p s m (boundedInputInclusion X Op p s h ≫ r) ≫ e.hom =
      boundedWordReachMap A s m := by
  rw [boundedInputMapPullback_inclusion, Category.assoc, he, boundedInputInclusion_reach]

/-- Named-operation word extension commutes with the actual pullback comparisons. -/
theorem boundedInputExtend_pullback (f : Y ⟶ X) (Op : S → S → Type u)
    (p : S → ℕ) {s t : S} (e : Op s t) (d : ℕ) :
    boundedInputExtend Y Op p e d ≫ (boundedInputModulePullbackIso f Op p t (d + 1)).inv =
      (boundedInputModulePullbackIso f Op p s d).inv ≫
        (Scheme.Modules.pullback f).map (boundedInputExtend X Op p e d) := by
  apply Sigma.hom_ext
  intro w
  simp only [boundedInputExtend, Sigma.ι_desc_assoc,
    boundedInputModulePullbackIso_inv_ι, boundedInputModulePullbackIso_inv_ι_assoc,
    ← Functor.map_comp, Sigma.ι_desc]
  rfl

/-- A free sheaf on finitely many actual named coordinates is finite locally free. -/
theorem coordinateSheaf_isFiniteLocallyFree (X : Scheme.{u}) (J : Type u) [Finite J] :
    IsFiniteLocallyFreeModule (coordinateSheaf X J) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  let A := Γ(X, U.1)
  let N := ModuleCat.of A (J →₀ A)
  refine ⟨N, CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨inferInstance, inferInstance⟩, ⟨?_⟩⟩
  exact tildeFinsupp J ≪≫ (coordinateSheafPullbackIso U.property.fromSpec J).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app (coordinateSheaf X J)).symm

/-- Finite bounded input words give an actual finite locally free source sheaf. -/
theorem boundedInputModule_isFiniteLocallyFree [Finite S] [∀ s t, Finite (Op s t)]
    (X : Scheme.{u}) (p : S → ℕ) (s : S) (d : ℕ) :
    IsFiniteLocallyFreeModule (boundedInputModule X Op p s d) := by
  obtain ⟨ι, U, cover, finite⟩ :=
    coordinateSheaf_isFiniteLocallyFree X (MinimalRing.InputCoordinate (Op := Op) p s d)
  refine ⟨ι, U, cover, fun i => ?_⟩
  obtain ⟨N, hN, ⟨eN⟩⟩ := finite i
  exact ⟨N, hN, ⟨eN ≪≫ (Scheme.Modules.restrictFunctor (U i).property.fromSpec).mapIso
    (inputCoordinateSheafIso X Op p s d).symm⟩⟩

variable [Fintype S] [∀ s t, Finite (Op s t)]

/-- The finite word cutoff in Lemma 23.8 and Theorem 6.12. -/
def wordBound (n : S → ℕ) : ℕ := (∑ s, n s) - 1

/-- The actual finite product of quotient Grassmann schemes on input words of length at most `d+1`. -/
def grassmannProduct (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) : Over (Spec (CommRingCat.of k)) :=
  ∏ᶜ (fun s => grassmannian k (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s))

/-- The actual universal state sheaf on the Grassmann product is pulled back from its factor. -/
def grassmannState (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) : (grassmannProduct k Op p n).left.Modules :=
  (Scheme.Modules.pullback
    (Pi.π (fun t => grassmannian k
      (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)) s).left).obj
        (grassmannUniversalQuotient k
          (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s))

/-- Each actual universal state on the product has the prescribed Grassmann quotient rank. -/
theorem grassmannState_rank (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    IsFiniteLocallyFreeOfRank (grassmannState k Op p n s) (n s) :=
  (grassmannUniversalQuotient_rank k
    (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s)).pullback
      (f := (Pi.π (fun t => grassmannian k
        (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)) s).left)

/-- The actual long-word universal quotient on the Grassmann product. -/
def grassmannLongProjection (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedInputModule (grassmannProduct k Op p n).left Op p s (wordBound n + 1) ⟶
      grassmannState k Op p n s := by
  let f := (Pi.π (fun t => grassmannian k
    (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)) s).left
  exact (inputCoordinateSheafIso _ Op p s (wordBound n + 1)).hom ≫
    (coordinateSheafPullbackIso f _).inv ≫ (Scheme.Modules.pullback f).map
      (grassmannUniversalProjection k
        (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s))

/-- Restrict the actual universal quotient to the short-word summands. -/
def grassmannShortProjection (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedInputModule (grassmannProduct k Op p n).left Op p s (wordBound n) ⟶ grassmannState k Op p n s :=
  boundedInputInclusion _ Op p s (Nat.le_succ _) ≫ grassmannLongProjection k Op p n s

/-- The actual short-word quotient maps are simultaneously surjective on an open subset. -/
theorem isOpen_shortProjectionSurjective (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) :
    IsOpen {x : (grassmannProduct k Op p n).left |
      ∀ s, Epi ((moduleStalkFunctor _ x).map (grassmannShortProjection k Op p n s))} := by
  have equal : {x : (grassmannProduct k Op p n).left |
      ∀ s, Epi ((moduleStalkFunctor _ x).map (grassmannShortProjection k Op p n s))} =
      ⋂ s, {x : (grassmannProduct k Op p n).left |
        Epi ((moduleStalkFunctor _ x).map (grassmannShortProjection k Op p n s))} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  rw [equal]
  apply isOpen_iInter_of_finite
  intro s
  exact isOpen_moduleStalk_epi _
    (coproduct_quasiCoherent _ (fun w : ShortInputWord Op s (wordBound n) =>
      (freeModule_isFiniteLocallyFree _ (p w.1.1)).quasiCoherent))
    ((grassmannUniversalQuotient_rank k
      (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s)).pullback
        (f := (Pi.π (fun t => grassmannian k
          (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)) s).left)).1

/-- The short-reachability open is defined by the actual short-word quotient maps. -/
def shortReachOpen (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) : (grassmannProduct k Op p n).left.Opens :=
  ⟨{x | ∀ s, Epi ((moduleStalkFunctor _ x).map (grassmannShortProjection k Op p n s))},
    isOpen_shortProjectionSurjective k Op p n⟩

/-- The actual open `G°`, with its coefficient base map. -/
def shortReachSpace (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((shortReachOpen k Op p n).ι ≫ (grassmannProduct k Op p n).hom)

/-- The universal state on `G°` is the actual restricted Grassmann quotient. -/
def shortReachState (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) : (shortReachSpace k Op p n).left.Modules :=
  (Scheme.Modules.pullback (shortReachOpen k Op p n).ι).obj (grassmannState k Op p n s)

/-- Restriction to the actual short-reachability open preserves the specified quotient rank. -/
theorem shortReachState_rank (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    IsFiniteLocallyFreeOfRank (shortReachState k Op p n s) (n s) :=
  (grassmannState_rank k Op p n s).pullback (f := (shortReachOpen k Op p n).ι)

/-- The actual long-word quotient on `G°`. -/
def shortReachLongProjection (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedInputModule (shortReachSpace k Op p n).left Op p s (wordBound n + 1) ⟶ shortReachState k Op p n s :=
  (boundedInputModulePullbackIso (shortReachOpen k Op p n).ι Op p s (wordBound n + 1)).inv ≫
    (Scheme.Modules.pullback (shortReachOpen k Op p n).ι).map (grassmannLongProjection k Op p n s)

/-- The actual short-word surjection on `G°`. -/
def shortReachProjection (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedInputModule (shortReachSpace k Op p n).left Op p s (wordBound n) ⟶ shortReachState k Op p n s :=
  boundedInputInclusion _ Op p s (Nat.le_succ _) ≫ shortReachLongProjection k Op p n s

/-- The universal short-word projection is genuinely surjective on `G°`. -/
theorem shortReachProjection_epi (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) : Epi (shortReachProjection k Op p n s) := by
  let f := (shortReachOpen k Op p n).ι
  have comparison : shortReachProjection k Op p n s =
      (boundedInputModulePullbackIso f Op p s (wordBound n)).inv ≫
        (Scheme.Modules.pullback f).map (grassmannShortProjection k Op p n s) := by
    change boundedInputInclusion _ Op p s (Nat.le_succ _) ≫
      ((boundedInputModulePullbackIso f Op p s (wordBound n + 1)).inv ≫
        (Scheme.Modules.pullback f).map (grassmannLongProjection k Op p n s)) = _
    rw [← Category.assoc, boundedInputInclusion_pullback, Category.assoc, ← Functor.map_comp]
    rfl
  have hsource : IsQuasiCoherentModule (boundedInputModule (grassmannProduct k Op p n).left
      Op p s (wordBound n)) :=
    coproduct_quasiCoherent _ (fun w : ShortInputWord Op s (wordBound n) =>
      (freeModule_isFiniteLocallyFree _ (p w.1.1)).quasiCoherent)
  have htarget : IsFiniteLocallyFreeModule (grassmannState k Op p n s) :=
    ((grassmannUniversalQuotient_rank k
      (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s)).pullback
        (f := (Pi.π (fun t => grassmannian k
          (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)) s).left)).1
  rw [comparison]
  have stalkEpi : Epi ((Scheme.Modules.pullback f).map (grassmannShortProjection k Op p n s)) := by
    apply epi_of_moduleStalk_epi
    intro y
    exact (epi_pullback_stalk_iff f _ hsource htarget y).mpr (y.property s)
  letI := stalkEpi
  infer_instance

/-- The actual short-word kernel is finite locally free, since its quotient locally splits. -/
theorem shortReachKernel_finiteLocallyFree (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    IsFiniteLocallyFreeModule (kernel (shortReachProjection k Op p n s)) := by
  letI := shortReachProjection_epi k Op p n s
  apply sheafKernel_finiteLocallyFree
  · exact (boundedInputModule_isFiniteLocallyFree (shortReachSpace k Op p n).left p s (wordBound n))
  · exact (((grassmannUniversalQuotient_rank k
      (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s)).pullback
        (f := (Pi.π (fun t => grassmannian k
          (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)) s).left)).pullback
          (f := (shortReachOpen k Op p n).ι)).1

/-- The actual short-word kernel commutes with arbitrary pullback of the locally split quotient. -/
def shortReachKernelPullbackIso (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) (T : Scheme.{u})
    (g : T ⟶ (shortReachSpace k Op p n).left) :
    (Scheme.Modules.pullback g).obj (kernel (shortReachProjection k Op p n s)) ≅
      kernel ((Scheme.Modules.pullback g).map (shortReachProjection k Op p n s)) := by
  letI := shortReachProjection_epi k Op p n s
  have source : IsQuasiCoherentModule
      (boundedInputModule (shortReachSpace k Op p n).left Op p s (wordBound n)) :=
    coproduct_quasiCoherent _ (fun w : ShortInputWord Op s (wordBound n) =>
      (freeModule_isFiniteLocallyFree _ (p w.1.1)).quasiCoherent)
  have target : IsFiniteLocallyFreeModule (shortReachState k Op p n s) :=
    (((grassmannUniversalQuotient_rank k
      (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s)).pullback
        (f := (Pi.π (fun t => grassmannian k
          (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)) s).left)).pullback
          (f := (shortReachOpen k Op p n).ι)).1
  letI := pullback_kernelComparison_isIso g (shortReachProjection k Op p n s) source target
  exact asIso (kernelComparison (shortReachProjection k Op p n s) (Scheme.Modules.pullback g))

/-- The actual kernel-operation map whose zero scheme forces operation descent. -/
def kernelOperationMap (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) {s t : S} (e : Op s t) :
    kernel (shortReachProjection k Op p n s) ⟶ shortReachState k Op p n t :=
  kernel.ι (shortReachProjection k Op p n s) ≫
    boundedInputExtend _ Op p e (wordBound n) ≫ shortReachLongProjection k Op p n t

/-- The closed zero scheme of all actual kernel-operation maps. -/
def operationZeroSpace (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) : Over (shortReachSpace k Op p n).left :=
  moduleMapFamilyZeroSpace
    (fun i : Σ s : S, Σ t : S, Op s t => kernel (shortReachProjection k Op p n i.1))
    (fun i : Σ s : S, Σ t : S, Op s t => shortReachState k Op p n i.2.1)
    (fun i => shortReachKernel_finiteLocallyFree k Op p n i.1)
    (fun i => (shortReachState_rank k Op p n i.2.1).1)
    (fun i => kernelOperationMap k Op p n i.2.2)

/-- The kernel-operation equations cut out a genuine closed subscheme. -/
theorem operationZeroSpace_closed (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) :
    IsClosedImmersion (operationZeroSpace k Op p n).hom := by
  dsimp only [operationZeroSpace]
  exact moduleMapFamilyZeroSpace_closed _ _ _ _ _

/-- On every test scheme, factoring through the zero scheme means precisely vanishing of the pulled maps. -/
theorem operationZeroSpace_factor_iff (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (T : Scheme.{u})
    (g : T ⟶ (shortReachSpace k Op p n).left) :
    Nonempty (Over.mk g ⟶ operationZeroSpace k Op p n) ↔
      ∀ (s t : S) (e : Op s t), (Scheme.Modules.pullback g).map (kernelOperationMap k Op p n e) = 0 := by
  dsimp only [operationZeroSpace]
  rw [moduleMapFamilyZeroSpace_factor_iff]
  constructor
  · intro h s t e
    exact h ⟨s, t, e⟩
  · intro h i
    exact h i.1 i.2.1 i.2.2

/-- Actual quotient states on the kernel-operation zero scheme. -/
def operationState (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) : (operationZeroSpace k Op p n).left.Modules :=
  (Scheme.Modules.pullback (operationZeroSpace k Op p n).hom).obj (shortReachState k Op p n s)

/-- The actual quotient states retain their specified ranks on the operation zero scheme. -/
theorem operationState_rank (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    IsFiniteLocallyFreeOfRank (operationState k Op p n s) (n s) :=
  (shortReachState_rank k Op p n s).pullback (f := (operationZeroSpace k Op p n).hom)

/-- The actual short-word surjection after imposing the kernel-operation equations. -/
def operationShortProjection (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedInputModule (operationZeroSpace k Op p n).left Op p s (wordBound n) ⟶ operationState k Op p n s :=
  (boundedInputModulePullbackIso (operationZeroSpace k Op p n).hom Op p s (wordBound n)).inv ≫
    (Scheme.Modules.pullback (operationZeroSpace k Op p n).hom).map (shortReachProjection k Op p n s)

/-- The corresponding actual long-word quotient on the operation zero scheme. -/
def operationLongProjection (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedInputModule (operationZeroSpace k Op p n).left Op p s (wordBound n + 1) ⟶ operationState k Op p n s :=
  (boundedInputModulePullbackIso (operationZeroSpace k Op p n).hom Op p s (wordBound n + 1)).inv ≫
    (Scheme.Modules.pullback (operationZeroSpace k Op p n).hom).map (shortReachLongProjection k Op p n s)

/-- The zero-scheme factorization kills the actual pulled kernel-operation composite. -/
private theorem operationKernel_equation (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) {s t : S} (e : Op s t) :
    (Scheme.Modules.pullback (operationZeroSpace k Op p n).hom).map
      (kernel.ι (shortReachProjection k Op p n s)) ≫
    (Scheme.Modules.pullback (operationZeroSpace k Op p n).hom).map
      (boundedInputExtend _ Op p e (wordBound n) ≫ shortReachLongProjection k Op p n t) = 0 := by
  have vanish := (operationZeroSpace_factor_iff k Op p n _ (operationZeroSpace k Op p n).hom).mp
    ⟨Over.homMk (𝟙 _)⟩ s t e
  simpa only [kernelOperationMap, Functor.map_comp, Category.assoc] using vanish

/-- The unique actual operation induced from the short-word quotient by its kernel equation. -/
def inducedOperation (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) {s t : S} (e : Op s t) :
    operationState k Op p n s ⟶ operationState k Op p n t := by
  letI := shortReachProjection_epi k Op p n s
  exact pullbackEpiDesc (operationZeroSpace k Op p n).hom (shortReachProjection k Op p n s)
    ((Scheme.Modules.pullback (operationZeroSpace k Op p n).hom).map
      (boundedInputExtend _ Op p e (wordBound n) ≫ shortReachLongProjection k Op p n t))
    (operationKernel_equation k Op p n e)

/-- The induced operation satisfies its actual quotient-descent equation. -/
theorem operationShortProjection_inducedOperation (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) {s t : S} (e : Op s t) :
    operationShortProjection k Op p n s ≫ inducedOperation k Op p n e =
      boundedInputExtend _ Op p e (wordBound n) ≫ operationLongProjection k Op p n t := by
  let g := (operationZeroSpace k Op p n).hom
  letI := shortReachProjection_epi k Op p n s
  have descent : (Scheme.Modules.pullback g).map (shortReachProjection k Op p n s) ≫
      inducedOperation k Op p n e =
      (Scheme.Modules.pullback g).map
        (boundedInputExtend _ Op p e (wordBound n) ≫ shortReachLongProjection k Op p n t) := by
    exact pullbackEpiDesc_comp g (shortReachProjection k Op p n s) _
      (operationKernel_equation k Op p n e)
  change ((boundedInputModulePullbackIso g Op p s (wordBound n)).inv ≫
    (Scheme.Modules.pullback g).map (shortReachProjection k Op p n s)) ≫ _ =
      boundedInputExtend _ Op p e (wordBound n) ≫
        ((boundedInputModulePullbackIso g Op p t (wordBound n + 1)).inv ≫
          (Scheme.Modules.pullback g).map (shortReachLongProjection k Op p n t))
  rw [Category.assoc, descent, Functor.map_comp, ← Category.assoc,
    ← boundedInputExtend_pullback, Category.assoc]

/-- The quotient-descent equation uniquely determines the actual induced operation. -/
theorem inducedOperation_unique (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) {s t : S} (e : Op s t)
    (f : operationState k Op p n s ⟶ operationState k Op p n t)
    (h : operationShortProjection k Op p n s ≫ f =
      boundedInputExtend _ Op p e (wordBound n) ≫ operationLongProjection k Op p n t) :
    f = inducedOperation k Op p n e := by
  let g := (operationZeroSpace k Op p n).hom
  letI := shortReachProjection_epi k Op p n s
  letI : Epi ((Scheme.Modules.pullback g).map (shortReachProjection k Op p n s)) :=
    (Scheme.Modules.pullback g).map_epi _
  letI : Epi (operationShortProjection k Op p n s) := by
    dsimp [operationShortProjection]
    infer_instance
  apply (cancel_epi (operationShortProjection k Op p n s)).1
  exact h.trans (operationShortProjection_inducedOperation k Op p n e).symm

/-- The actual input is already specified by the empty-word summand of the universal quotient. -/
def inducedInput (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    freeModule (operationZeroSpace k Op p n).left (p s) ⟶ operationState k Op p n s :=
  Sigma.ι (fun w : ShortInputWord Op s (wordBound n) => freeModule _ (p w.1.1))
    ⟨⟨s, Word.nil s⟩, Nat.zero_le _⟩ ≫ operationShortProjection k Op p n s

/-- The pulled short quotient is the restriction of the pulled long quotient. -/
private theorem operationShortProjection_eq (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    operationShortProjection k Op p n s =
      boundedInputInclusion _ Op p s (Nat.le_succ _) ≫ operationLongProjection k Op p n s := by
  let g := (operationZeroSpace k Op p n).hom
  change (boundedInputModulePullbackIso g Op p s (wordBound n)).inv ≫
      (Scheme.Modules.pullback g).map
        (boundedInputInclusion _ Op p s (Nat.le_succ _) ≫ shortReachLongProjection k Op p n s) =
    boundedInputInclusion _ Op p s (Nat.le_succ _) ≫
      ((boundedInputModulePullbackIso g Op p s (wordBound n + 1)).inv ≫
        (Scheme.Modules.pullback g).map (shortReachLongProjection k Op p n s))
  rw [← Category.assoc, boundedInputInclusion_pullback, Category.assoc, ← Functor.map_comp]

/-- For reachability calculations the induced input and operations already form an actual system. -/
private def operationReachSystem (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) :
    LinearSystem (operationZeroSpace k Op p n).left Op p (fun _ => 0) where
  carrier := operationState k Op p n
  input := inducedInput k Op p n
  operation := inducedOperation k Op p n
  observe _ := 0

/-- Every named long quotient column is obtained by its actual input followed by its word. -/
private theorem operationLongProjection_column (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) {a b : S} (w : Word Op a b)
    (hw : w.length ≤ wordBound n + 1) :
    Sigma.ι (fun v : ShortInputWord Op b (wordBound n + 1) =>
      freeModule (operationZeroSpace k Op p n).left (p v.1.1)) ⟨⟨a, w⟩, hw⟩ ≫
      operationLongProjection k Op p n b =
    inducedInput k Op p n a ≫ evaluate (operationReachSystem k Op p n) w := by
  induction w with
  | nil =>
    have restrict := congrArg (fun g =>
      Sigma.ι (fun v : ShortInputWord Op a (wordBound n) =>
        freeModule (operationZeroSpace k Op p n).left (p v.1.1))
          ⟨⟨a, Word.nil a⟩, Nat.zero_le _⟩ ≫ g) (operationShortProjection_eq k Op p n a)
    simpa only [inducedInput, evaluate_nil, Category.comp_id, boundedInputInclusion,
      Sigma.ι_desc_assoc, MinimalRing.shortInputWordInclusion] using restrict.symm
  | @snoc b c w e ih =>
    have hwshort : w.length ≤ wordBound n := Nat.le_of_succ_le_succ hw
    have descent := congrArg (fun g =>
      Sigma.ι (fun v : ShortInputWord Op b (wordBound n) =>
        freeModule (operationZeroSpace k Op p n).left (p v.1.1)) ⟨⟨a, w⟩, hwshort⟩ ≫ g)
        (operationShortProjection_inducedOperation k Op p n e)
    dsimp only at descent
    rw [← Category.assoc, operationShortProjection_eq] at descent
    simp only [← Category.assoc, boundedInputInclusion, Sigma.ι_desc,
      MinimalRing.shortInputWordInclusion, boundedInputExtend,
      MinimalRing.shortInputWordExtend] at descent
    change (Sigma.ι (fun v : ShortInputWord Op b (wordBound n + 1) =>
        freeModule (operationZeroSpace k Op p n).left (p v.1.1))
          ⟨⟨a, w⟩, hwshort.trans (Nat.le_succ _)⟩ ≫ operationLongProjection k Op p n b) ≫
        inducedOperation k Op p n e =
      Sigma.ι (fun v : ShortInputWord Op c (wordBound n + 1) =>
        freeModule (operationZeroSpace k Op p n).left (p v.1.1))
          ⟨⟨a, Word.snoc w e⟩, hw⟩ ≫ operationLongProjection k Op p n c at descent
    rw [ih (hwshort.trans (Nat.le_succ _))] at descent
    change _ = inducedInput k Op p n a ≫
      (evaluate (operationReachSystem k Op p n) w ≫ inducedOperation k Op p n e)
    exact descent.symm.trans (Category.assoc _ _ _)

/-- Long-word reachability is the actual quotient used in its construction. -/
private theorem operationReachSystem_longReach (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedWordReachMap (operationReachSystem k Op p n) s (wordBound n + 1) =
      operationLongProjection k Op p n s := by
  apply Sigma.hom_ext
  intro w
  rw [ι_boundedWordReachMap]
  exact (operationLongProjection_column k Op p n w.1.2 w.2).symm

/-- Short-word reachability is the actual restriction of that long-word quotient. -/
private theorem operationReachSystem_reach (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p n : S → ℕ) (s : S) :
    boundedWordReachMap (operationReachSystem k Op p n) s (wordBound n) =
      operationShortProjection k Op p n s := by
  rw [← boundedInputInclusion_reach (operationReachSystem k Op p n) s (Nat.le_succ _),
    operationReachSystem_longReach, ← operationShortProjection_eq]

/-- The actual total space of the finite-rank bundle of all output maps. -/
def observationBundle (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) : Over (operationZeroSpace k Op p n).left :=
  moduleHomBundle (operationState k Op p n) (fun s => freeModule _ (q s))
    (fun s => (operationState_rank k Op p n s).1)
    (fun s => freeModule_isFiniteLocallyFree _ (q s))

/-- Its tautological output map is an actual module-sheaf morphism. -/
def universalObservation (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) (s : S) :
    (Scheme.Modules.pullback (observationBundle k Op p q n).hom).obj (operationState k Op p n s) ⟶
      freeModule (observationBundle k Op p q n).left (q s) :=
  moduleHomBundleUniversalMap (operationState k Op p n) (fun t => freeModule _ (q t))
    (fun t => (operationState_rank k Op p n t).1)
    (fun t => freeModule_isFiniteLocallyFree _ (q t)) s ≫
      (freeModulePullbackIso (observationBundle k Op p q n).hom (q s)).hom

/-- The observation bundle represents every choice of actual output maps on every test scheme. -/
def observationBundleHomEquiv (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) (T : Scheme.{u})
    (g : T ⟶ (operationZeroSpace k Op p n).left) :
    (Over.mk g ⟶ observationBundle k Op p q n) ≃
      (∀ s, (Scheme.Modules.pullback g).obj (operationState k Op p n s) ⟶ freeModule T (q s)) :=
  (moduleHomBundleHomEquiv (operationState k Op p n) (fun s => freeModule _ (q s))
    (fun s => (operationState_rank k Op p n s).1)
    (fun s => freeModule_isFiniteLocallyFree _ (q s)) g).trans
      (Equiv.piCongrRight (fun s => Iso.homCongr (Iso.refl _) (freeModulePullbackIso g (q s))))

/-- The observation point equivalence retains the actual fixed-output comparison. -/
theorem observationBundleHomEquiv_apply (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) (T : Scheme.{u})
    (g : T ⟶ (operationZeroSpace k Op p n).left) (a : Over.mk g ⟶ observationBundle k Op p q n) (s : S) :
    observationBundleHomEquiv k Op p q n T g a s =
      moduleHomBundleHomEquiv (operationState k Op p n) (fun t => freeModule _ (q t))
        (fun t => (operationState_rank k Op p n t).1)
        (fun t => freeModule_isFiniteLocallyFree _ (q t)) g a s ≫ (freeModulePullbackIso g (q s)).hom := by
  change 𝟙 ((Scheme.Modules.pullback g).obj (operationState k Op p n s)) ≫
    moduleHomBundleHomEquiv (operationState k Op p n) (fun t => freeModule _ (q t))
      (fun t => (operationState_rank k Op p n t).1)
      (fun t => freeModule_isFiniteLocallyFree _ (q t)) g a s ≫ (freeModulePullbackIso g (q s)).hom = _
  exact Category.id_comp _

/-- Every chosen output map is the actual pullback of the tautological observation map. -/
theorem observationBundleHomEquiv_universal (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) (T : Scheme.{u})
    (g : T ⟶ (operationZeroSpace k Op p n).left) (a : Over.mk g ⟶ observationBundle k Op p q n) (s : S) :
    (Scheme.Modules.pullback a.left).map (universalObservation k Op p q n s) ≫
      (freeModulePullbackIso a.left (q s)).hom =
    (Scheme.Modules.pullbackComp a.left (observationBundle k Op p q n).hom).hom.app (operationState k Op p n s) ≫
      (Scheme.Modules.pullbackCongr (Over.w a)).hom.app (operationState k Op p n s) ≫
      observationBundleHomEquiv k Op p q n T g a s := by
  rw [observationBundleHomEquiv_apply]
  exact moduleHomBundleFixedOutput_universal (operationState k Op p n)
    (fun t => (operationState_rank k Op p n t).1) q g a s

/-- The trivial affine-space bundle, expressed as an actual object of the slice category. -/
def affineSpaceOver (T : Scheme.{u}) (m : ℕ) : Over T :=
  Over.mk ((AffineSpace (Fin m) T) ↘ T)

/-- The observation space is locally the finite-rank affine bundle of the expected dimension. -/
theorem observationBundle_locallyTrivial (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) :
    ∀ x : (operationZeroSpace k Op p n).left, ∃ U : (operationZeroSpace k Op p n).left.Opens,
      x ∈ U ∧ Nonempty ((Over.pullback U.ι).obj (observationBundle k Op p q n) ≅
        affineSpaceOver U (∑ s, n s * q s)) := by
  intro x
  obtain ⟨U, hx, e⟩ := moduleHomBundle_locallyTrivial_of_rank
    (operationState k Op p n) (fun s => freeModule _ (q s)) n q
    (fun s => operationState_rank k Op p n s)
    (fun s => RealizationFamilies.Marked.freeModuleSheaf_finiteLocallyFreeOfRank _ (q s)) x
  exact ⟨U.1, hx, e⟩

/-- The actual universal system on the observation bundle. -/
def observationSystem (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) :
    LinearSystem (observationBundle k Op p q n).left Op p q where
  carrier s := (Scheme.Modules.pullback (observationBundle k Op p q n).hom).obj (operationState k Op p n s)
  input s := (freeModulePullbackIso (observationBundle k Op p q n).hom (p s)).inv ≫
    (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map (inducedInput k Op p n s)
  operation e := (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map (inducedOperation k Op p n e)
  observe s := universalObservation k Op p q n s

/-- The observation bundle's actual coefficient base map. -/
def observationBaseMap (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) :
    (observationBundle k Op p q n).left ⟶ Spec (CommRingCat.of k) :=
  (observationBundle k Op p q n).hom ≫ (operationZeroSpace k Op p n).hom ≫ (shortReachSpace k Op p n).hom

/-- The universal observation system has the prescribed actual carrier ranks. -/
theorem observationSystem_ranks (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) : HasRanks (observationSystem k Op p q n) n := by
  intro s
  exact (operationState_rank k Op p n s).pullback (f := (observationBundle k Op p q n).hom)

/-- Output choices leave the actual pulled input-word evaluation unchanged. -/
private theorem observationSystem_evaluate (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) {s t : S} (w : Word Op s t) :
    evaluate (observationSystem k Op p q n) w =
      (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map
        (evaluate (operationReachSystem k Op p n) w) := by
  induction w with
  | nil => exact (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map_id _ |>.symm
  | snoc w e ih =>
    rw [evaluate_snoc, ih, evaluate_snoc, Functor.map_comp]
    rfl

/-- The pulled reachability map retains every actual named input column. -/
private theorem observationSystem_reach_pullback (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) (s : S) (d : ℕ) :
    boundedWordReachMap (observationSystem k Op p q n) s d =
      (boundedInputModulePullbackIso (observationBundle k Op p q n).hom Op p s d).inv ≫
        (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map
          (boundedWordReachMap (operationReachSystem k Op p n) s d) := by
  apply Sigma.hom_ext
  intro w
  rw [boundedInputModulePullbackIso_inv_ι_assoc, ← Functor.map_comp]
  simp only [ι_boundedWordReachMap, observationSystem_evaluate, Functor.map_comp]
  change ((freeModulePullbackIso (observationBundle k Op p q n).hom (p w.1.1)).inv ≫
      (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map (inducedInput k Op p n w.1.1)) ≫
      (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map
        (evaluate (operationReachSystem k Op p n) w.1.2) = _
  exact Category.assoc _ _ _

/-- The reconstructed short reachability map is the actual pulled-back universal quotient. -/
theorem observationSystem_reach (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) (s : S) :
    boundedWordReachMap (observationSystem k Op p q n) s (wordBound n) =
      (boundedInputModulePullbackIso (observationBundle k Op p q n).hom Op p s (wordBound n)).inv ≫
        (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map (operationShortProjection k Op p n s) := by
  rw [observationSystem_reach_pullback, operationReachSystem_reach]

/-- Every long universal column is also the actual reconstructed input-word column. -/
theorem observationSystem_longReach (k : Type u) [CommRing k] (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (p q n : S → ℕ) (s : S) :
    boundedWordReachMap (observationSystem k Op p q n) s (wordBound n + 1) =
      (boundedInputModulePullbackIso (observationBundle k Op p q n).hom Op p s (wordBound n + 1)).inv ≫
        (Scheme.Modules.pullback (observationBundle k Op p q n).hom).map (operationLongProjection k Op p n s) := by
  rw [observationSystem_reach_pullback, operationReachSystem_longReach]

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Every actual typed port of a prescribed-rank system is finite locally free. -/
private theorem sheafAtPort_finiteLocallyFree (A : LinearSystem X Op p q)
    (n : S → ℕ) (h : HasRanks A n) (a : LinearPort S) :
    IsFiniteLocallyFreeModule (sheafAtPort A a) := by
  cases a with
  | state s => exact (h s).1
  | input s => exact freeModule_isFiniteLocallyFree X (p s)
  | output s => exact freeModule_isFiniteLocallyFree X (q s)

/-- Each written Law gives its actual sheaf-map residual on the observation bundle. -/
def linearLawResidualMap (P : LinearLawPresentation k Op) (p q n : S → ℕ) (i : P.Index) :
    sheafAtPort (observationSystem k Op p q n) (P.law i).source ⟶
      sheafAtPort (observationSystem k Op p q n) (P.law i).target :=
  evaluateSheafLinearExpression (observationBaseMap k Op p q n)
      (observationSystem k Op p q n) (P.law i).left -
    evaluateSheafLinearExpression (observationBaseMap k Op p q n)
      (observationSystem k Op p q n) (P.law i).right

/-- Pullback vanishing of the actual residuals is precisely satisfaction of every written Law. -/
theorem linearLawResidualMap_pullback_zero_iff (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (T : Scheme.{u}) (g : T ⟶ (observationBundle k Op p q n).left) :
    (∀ i, (Scheme.Modules.pullback g).map (linearLawResidualMap P p q n i) = 0) ↔
      SatisfiesLinearLaws P (g ≫ observationBaseMap k Op p q n)
        (pullbackSystem g (observationSystem k Op p q n)) := by
  rw [satisfiesLinearLaws_iff_sheaf]
  constructor
  · intro h i
    have equal := h i
    rw [linearLawResidualMap, Functor.map_sub, sub_eq_zero] at equal
    apply (cancel_epi (sheafAtPortPullbackIso g (observationSystem k Op p q n) (P.law i).source).hom).1
    rw [← evaluateSheafLinearExpression_pullback, ← evaluateSheafLinearExpression_pullback, equal]
  · intro h i
    rw [linearLawResidualMap, Functor.map_sub, sub_eq_zero]
    apply (cancel_mono (sheafAtPortPullbackIso g (observationSystem k Op p q n) (P.law i).target).hom).1
    rw [evaluateSheafLinearExpression_pullback, evaluateSheafLinearExpression_pullback, h i]

/-- All written Law residuals cut out an actual closed subscheme of the observation bundle. -/
def linearLawSpace (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    Over (observationBundle k Op p q n).left :=
  moduleMapFamilyZeroSpace
    (fun i => sheafAtPort (observationSystem k Op p q n) (P.law i).source)
    (fun i => sheafAtPort (observationSystem k Op p q n) (P.law i).target)
    (fun i => sheafAtPort_finiteLocallyFree _ n (observationSystem_ranks k Op p q n) (P.law i).source)
    (fun i => sheafAtPort_finiteLocallyFree _ n (observationSystem_ranks k Op p q n) (P.law i).target)
    (linearLawResidualMap P p q n)

/-- Arbitrarily many written linear Laws still define a genuine closed immersion. -/
theorem linearLawSpace_closed (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    IsClosedImmersion (linearLawSpace P p q n).hom := by
  dsimp only [linearLawSpace]
  exact moduleMapFamilyZeroSpace_closed _ _ _ _ _

/-- The Law zero scheme represents the actual complete family of written equations on every test. -/
theorem linearLawSpace_factor_iff (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (T : Scheme.{u}) (g : T ⟶ (observationBundle k Op p q n).left) :
    Nonempty (Over.mk g ⟶ linearLawSpace P p q n) ↔
      SatisfiesLinearLaws P (g ≫ observationBaseMap k Op p q n) (pullbackSystem g (observationSystem k Op p q n)) := by
  dsimp only [linearLawSpace]
  rw [moduleMapFamilyZeroSpace_factor_iff]
  exact linearLawResidualMap_pullback_zero_iff P p q n T g

/-- The actual universal system on the written-Law zero scheme. -/
def lawSystem (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    LinearSystem (linearLawSpace P p q n).left Op p q :=
  pullbackSystem (linearLawSpace P p q n).hom (observationSystem k Op p q n)

/-- The actual base map on the written-Law zero scheme. -/
def lawBaseMap (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    (linearLawSpace P p q n).left ⟶ Spec (CommRingCat.of k) :=
  (linearLawSpace P p q n).hom ≫ observationBaseMap k Op p q n

/-- The actual universal system satisfies every written Law. -/
theorem lawSystem_laws (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    SatisfiesLinearLaws P (lawBaseMap P p q n) (lawSystem P p q n) := by
  exact (linearLawSpace_factor_iff P p q n _ (linearLawSpace P p q n).hom).mp
    ⟨Over.homMk (𝟙 _)⟩

/-- The universal Law system retains its prescribed actual ranks. -/
theorem lawSystem_ranks (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    HasRanks (lawSystem P p q n) n :=
  (observationSystem_ranks k Op p q n).pullback _

/-- Its short-word reachability remains an actual sheaf surjection. -/
theorem lawSystem_reach_epi (P : LinearLawPresentation k Op) (p q n : S → ℕ) (s : S) :
    Epi (boundedWordReachMap (lawSystem P p q n) s (wordBound n)) := by
  have observationEpi : Epi (boundedWordReachMap (observationSystem k Op p q n) s (wordBound n)) := by
    rw [observationSystem_reach]
    letI := shortReachProjection_epi k Op p n s
    letI : Epi (operationShortProjection k Op p n s) := by
      dsimp [operationShortProjection]
      infer_instance
    infer_instance
  change Epi (boundedWordReachMap
    (pullbackSystem (linearLawSpace P p q n).hom (observationSystem k Op p q n)) s (wordBound n))
  rw [boundedWordReachMap_pullback]
  letI := observationEpi
  infer_instance

/-- The remaining dual-observation surjectivity condition cuts out an actual open subset. -/
theorem isOpen_dualObservation (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    IsOpen {x : (linearLawSpace P p q n).left | ∀ s,
      Epi ((moduleStalkFunctor _ x).map (dualMap (boundedObservationMap (lawSystem P p q n) s (wordBound n))))} := by
  have equal : {x : (linearLawSpace P p q n).left | ∀ s,
      Epi ((moduleStalkFunctor _ x).map
        (dualMap (boundedObservationMap (lawSystem P p q n) s (wordBound n))))} =
      ⋂ s, {x : (linearLawSpace P p q n).left |
        Epi ((moduleStalkFunctor _ x).map
          (dualMap (boundedObservationMap (lawSystem P p q n) s (wordBound n))))} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  rw [equal]
  apply isOpen_iInter_of_finite
  intro s
  exact isOpen_moduleStalk_epi _
    (dualModule_isFiniteLocallyFree _ (boundedOutputModule_isFiniteLocallyFree s (wordBound n))).quasiCoherent
    (dualModule_isFiniteLocallyFree _ (lawSystem_ranks P p q n s).1)

/-- The final open condition uses the actual dual of finite-word observation. -/
def dualObservationOpen (P : LinearLawPresentation k Op) (p q n : S → ℕ) : (linearLawSpace P p q n).left.Opens :=
  ⟨{x | ∀ s, Epi ((moduleStalkFunctor _ x).map
    (dualMap (boundedObservationMap (lawSystem P p q n) s (wordBound n))))},
    isOpen_dualObservation P p q n⟩

/-- The actual minimal-realization scheme obtained through all Grassmann, equation, and open stages. -/
def minimalScheme (P : LinearLawPresentation k Op) (p q n : S → ℕ) : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((dualObservationOpen P p q n).ι ≫ lawBaseMap P p q n)

/-- Its universal system is the actual restriction of the constructed universal Law system. -/
def universalMinimalSystem (P : LinearLawPresentation k Op) (p q n : S → ℕ) :
    LinearSystem (minimalScheme P p q n).left Op p q :=
  pullbackSystem (dualObservationOpen P p q n).ι (lawSystem P p q n)

/-- The constructed universal realization has its specified rank, written Laws, and actual all-word minimality. -/
theorem universalMinimalSystem_property (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) :
    HasRanks (universalMinimalSystem P p q n) n ∧
      SatisfiesLinearLaws P (minimalScheme P p q n).hom (universalMinimalSystem P p q n) ∧
        IsMinimal (universalMinimalSystem P p q n) := by
  have hrank := lawSystem_ranks P p q n
  refine ⟨hrank.pullback _, (lawSystem_laws P p q n).pullback _, ?_⟩
  apply (isMinimal_pullback_iff (lawSystem P p q n) n hrank hpositive
    (dualObservationOpen P p q n).ι).mpr
  intro x
  change MinimalAt (lawSystem P p q n) (wordBound n)
    ((dualObservationOpen P p q n).ι x)
  refine ⟨fun s => ?_, x.property⟩
  letI := lawSystem_reach_epi P p q n s
  exact epi_moduleStalk_of_epi _
    (coproduct_quasiCoherent _ (fun w : ShortInputWord Op s (wordBound n) =>
      (freeModule_isFiniteLocallyFree _ (p w.1.1)).quasiCoherent)) (hrank s).1.quasiCoherent _

/-- The realization predicate combines actual ranks, the written syntax, and the two all-word surjections. -/
def minimalRealizationProperty (P : LinearLawPresentation k Op) (n : S → ℕ)
    (b : X ⟶ Spec (CommRingCat.of k)) : ObjectProperty (LinearSystem X Op p q) := fun A =>
  HasRanks A n ∧ SatisfiesLinearLaws P b A ∧ IsMinimal A

/-- Actual minimal realizations and every structure-preserving sheaf morphism over the fixed test scheme. -/
abbrev MinimalRealization (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) :=
  (minimalRealizationProperty (p := p) (q := q) P n b).FullSubcategory

/-- Reachability makes every structure-preserving map between fixed minimal realizations unique. -/
instance minimalRealization_hom_subsingleton (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (A B : MinimalRealization P p q n b) :
    Subsingleton (A ⟶ B) := by
  haveI := LinearSystem.hom_subsingleton_of_reachable (A := A.obj) (B := B.obj) A.property.2.2.1
  exact ⟨fun f g => ObjectProperty.hom_ext _ (Subsingleton.elim f.hom g.hom)⟩

/-- Actual scheme pullback acts on the full category of minimal realizations. -/
def minimalRealizationPullback (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    {b : X ⟶ Spec (CommRingCat.of k)} (f : Y ⟶ X) :
    MinimalRealization P p q n b ⥤ MinimalRealization P p q n (f ≫ b) :=
  (minimalRealizationProperty (p := p) (q := q) P n (f ≫ b)).lift
    ((minimalRealizationProperty (p := p) (q := q) P n b).ι ⋙ LinearSystem.pullbackFunctor f)
    (fun A => ⟨A.property.1.pullback f, A.property.2.1.pullback f,
      IsMinimal.pullback f A.property.1 A.property.2.2⟩)

/-- Pullback of the constructed universal system gives the representation functor on every test scheme. -/
def universalPullbackFunctor (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k))) :
    Discrete (T ⟶ minimalScheme P p q n) ⥤ Core (MinimalRealization P p q n T.hom) :=
  Discrete.functor (fun f => Core.mk ⟨pullbackSystem f.left (universalMinimalSystem P p q n), by
    obtain ⟨hrank, hlaws, hminimal⟩ := universalMinimalSystem_property P p q n hpositive
    refine ⟨hrank.pullback f.left, ?_, IsMinimal.pullback f.left hrank hminimal⟩
    have triangle : f.left ≫ (minimalScheme P p q n).hom = T.hom := Over.w f
    exact triangle ▸ hlaws.pullback f.left⟩)

end

end SHIGURE.MinimalScheme
