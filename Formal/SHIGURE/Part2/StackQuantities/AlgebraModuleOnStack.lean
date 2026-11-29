import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.StackQuantities.PrimitiveTypes
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentAlgebraOnStack
import Formal.SHIGURE.Part2.Schemes.FppfAlgebraDescent

/-! # The native module underlying a quasi-coherent algebra on a stack

The module and its adjoint transitions are the original algebra carrier.
Quasi-coherence and coherence require only the algebra. Its canonical
Cartesian lifts give module isomorphisms. For all arrows in the category of
tests, Cartesianity additionally uses the original groupoid-valued base.
-/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u
variable {F : StackGeometry.SchemePF.{u}}

/-- The actual underlying module family of an existing Cartesian algebra. -/
def algebraModuleOnStack (C : QuasiCoherentAlgebraOnStack F) : ModuleOnStackData F where
  module T := algebraUnderlyingModule (C.algebra T).algebraSheaf
  transition f := ((Scheme.Modules.pullbackPushforwardAdjunction f.base).homEquiv _ _).symm
    (algebraUnderlyingDirectImageMap f.base (C.transition f))

/-- Convert a module map into a pushforward into the corresponding map out of the pullback using
the module adjunction. -/
private abbrev moduleMate {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward f).obj N) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm a

/-- The composite adjunction sends two successive module mates to the original direct-image maps
composed through pushforward. -/
private theorem composed_moduleMate {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {M : X.Modules} {N : Y.Modules} {K : Z.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward f).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj K) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g)).homEquiv M K
        ((Scheme.Modules.pullback g).map (moduleMate f a) ≫ moduleMate g b) =
      a ≫ (Scheme.Modules.pushforward f).map b := by
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M
    ((Scheme.Modules.pushforward g).obj K)
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
      ((Scheme.Modules.pullback f).obj M) K
      ((Scheme.Modules.pullback g).map (moduleMate f a) ≫ moduleMate g b)) = _
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]

/-- Precomposing by the inverse module pullback comparison identifies the single adjunction mate
with the iterated adjunction mate followed by pushforward composition. -/
private theorem pullbackComp_module_homEquiv {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules) (K : Z.Modules)
    (t : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M) ⟶ K) :
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv M K
        ((Scheme.Modules.pullbackComp g f).inv.app M ≫ t) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
        (Scheme.Modules.pullbackPushforwardAdjunction g)).homEquiv M K t ≫
          (Scheme.Modules.pushforwardComp g f).hom.app K := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    pullbackComp_inv_unit, Category.assoc,
    ← (Scheme.Modules.pushforwardComp g f).hom.naturality t]
  rw [Adjunction.homEquiv_unit, Adjunction.comp_unit_app]
  simp only [Category.assoc]

/-- The mate of two successive direct-image maps factors through inverse pullback composition, the
pullback of the first mate, and the second mate. -/
private theorem moduleMate_comp {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {M : X.Modules} {N : Y.Modules} {K : Z.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward f).obj N)
    (b : N ⟶ (Scheme.Modules.pushforward g).obj K) :
    moduleMate (g ≫ f) (a ≫ (Scheme.Modules.pushforward f).map b ≫
      (Scheme.Modules.pushforwardComp g f).hom.app K) =
    (Scheme.Modules.pullbackComp g f).inv.app M ≫
      (Scheme.Modules.pullback g).map (moduleMate f a) ≫ moduleMate g b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv M K).injective
  rw [Equiv.apply_symm_apply, pullbackComp_module_homEquiv, composed_moduleMate]
  simp only [Category.assoc]

/-- The module mate of the underlying algebra identity transition is the canonical identity-
pullback comparison. -/
private theorem underlying_identity_mate (X : Scheme.{u}) (A : Under X.sheaf) :
    moduleMate (𝟙 X) (algebraUnderlyingDirectImageMap (𝟙 X)
      ((pushforwardAlgebraId X).inv.app A)) =
      (Scheme.Modules.pullbackId X).hom.app (algebraUnderlyingModule A) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  change algebraUnderlyingDirectImageMap (𝟙 X) ((pushforwardAlgebraId X).inv.app A) =
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv
      (algebraUnderlyingModule A) (algebraUnderlyingModule A)
      ((Scheme.Modules.pullbackId X).hom.app (algebraUnderlyingModule A))
  rw [pullbackId_homEquiv]
  ext U x
  rfl

/-- Over the identity base map, the module mate is the identity-pullback comparison followed by
the normalized underlying algebra map. -/
private theorem underlying_vertical_mate (X : Scheme.{u}) {A B : Under X.sheaf}
    (a : A ⟶ (pushforwardAlgebra (𝟙 X)).obj B) :
    moduleMate (𝟙 X) (algebraUnderlyingDirectImageMap (𝟙 X) a) =
      (Scheme.Modules.pullbackId X).hom.app (algebraUnderlyingModule A) ≫
        (algebraUnderlyingFunctor X).map (a ≫ (pushforwardAlgebraId X).hom.app B) := by
  let b : algebraUnderlyingModule A ⟶ algebraUnderlyingModule B :=
    (algebraUnderlyingFunctor X).map (a ≫ (pushforwardAlgebraId X).hom.app B)
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right]
  change algebraUnderlyingDirectImageMap (𝟙 X) a =
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv
      (algebraUnderlyingModule A) (algebraUnderlyingModule A)
      ((Scheme.Modules.pullbackId X).hom.app (algebraUnderlyingModule A)) ≫
        (Scheme.Modules.pushforward (𝟙 X)).map b
  rw [pullbackId_homEquiv]
  have h : algebraUnderlyingDirectImageMap (𝟙 X) a =
      b ≫ (Scheme.Modules.pushforwardId X).inv.app (algebraUnderlyingModule B) := by
    ext U x
    rfl
  exact h.trans ((Scheme.Modules.pushforwardId X).inv.naturality b)

/-- Evaluation of the native family is the original actual algebra module. -/
theorem algebraModuleOnStack_module (C : QuasiCoherentAlgebraOnStack F)
    (T : CoGrothendieck F) :
    (algebraModuleOnStack C).module T = algebraUnderlyingModule (C.algebra T).algebraSheaf := rfl

/-- Each original algebra carrier is quasi-coherent on the actual test scheme. -/
theorem algebraModuleOnStack_quasiCoherent (C : QuasiCoherentAlgebraOnStack F) :
    (algebraModuleOnStack C).IsQuasiCoherent := by
  intro T
  exact (C.algebra T).algebraSheaf_quasiCoherent

/-- The module transition is the original algebra mate followed by the
canonical, proved underlying-module pullback comparison. -/
theorem algebraModuleOnStack_transition (C : QuasiCoherentAlgebraOnStack F)
    {S T : CoGrothendieck F} (f : S ⟶ T) :
    (algebraModuleOnStack C).transition f =
      pullbackAlgebraUnderlyingMap f.base (C.algebra T).algebraSheaf ≫
        (algebraUnderlyingFunctor S.base).map
          (((pullbackAlgebraAdjunction f.base).homEquiv _ _).symm (C.transition f)) :=
  (algebraAdjoint_underlying f.base (C.transition f)).symm

/-- Under the actual module adjunction, the native transition is exactly
the original direct-image map on algebra sections. -/
theorem algebraModuleOnStack_transition_homEquiv (C : QuasiCoherentAlgebraOnStack F)
    {S T : CoGrothendieck F} (f : S ⟶ T) :
    (Scheme.Modules.pullbackPushforwardAdjunction f.base).homEquiv _ _
      ((algebraModuleOnStack C).transition f) =
        algebraUnderlyingDirectImageMap f.base (C.transition f) :=
  Equiv.apply_symm_apply _ _

/-- Identity and composition come from the original algebra transitions
and the canonical module adjunctions, without any groupoid assumption. -/
theorem algebraModuleOnStack_isCoherent (C : QuasiCoherentAlgebraOnStack F) :
    (algebraModuleOnStack C).IsCoherent := by
  constructor
  · intro T
    change moduleMate (𝟙 T.base) (algebraUnderlyingDirectImageMap _ (C.transition (𝟙 T))) = _
    rw [C.transition_id]
    exact underlying_identity_mate T.base (C.algebra T).algebraSheaf
  · intro T₀ T₁ T₂ f g
    change moduleMate (f.base ≫ g.base)
      (algebraUnderlyingDirectImageMap _ (C.transition (f ≫ g))) = _
    rw [C.transition_comp, ← algebraUnderlyingDirectImageMap_comp, moduleMate_comp]
    rfl

/-- A canonical Cartesian lift has an invertible module transition,
using only the original algebra Cartesian comparison. -/
theorem algebraModuleOnStack_cartesianLift (C : QuasiCoherentAlgebraOnStack F)
    {S T : Scheme.{u}} (f : S ⟶ T) (N : F.obj (.mk (op T))) :
    IsIso ((algebraModuleOnStack C).transition (CoGrothendieck.cartesianLift N f)) := by
  haveI := C.cartesian f N
  haveI := pullbackAlgebraUnderlyingMap_isIso f
    (C.algebra (⟨T, N⟩ : CoGrothendieck F)).algebraSheaf_quasiCoherent
  rw [algebraModuleOnStack_transition]
  infer_instance

/-- On a vertical arrow, the native transition is the actual module
map of the original fiberwise algebra functor, after pullback identity. -/
theorem algebraModuleOnStack_vertical (C : QuasiCoherentAlgebraOnStack F)
    {X : Scheme.{u}} {M N : F.obj (.mk (op X))} (a : M ⟶ N) :
    (algebraModuleOnStack C).transition ((CoGrothendieck.ι F X).map a) =
      (Scheme.Modules.pullbackId X).hom.app
        ((algebraModuleOnStack C).module (⟨X, N⟩ : CoGrothendieck F)) ≫
          (algebraUnderlyingFunctor X).map ((C.algebraFunctor X).map a.op) :=
  underlying_vertical_mate X (C.transition ((CoGrothendieck.ι F X).map a))

/-- Equality of structural test arrows transports invertibility of the corresponding module
transition. -/
private theorem transition_isIso_congr (E : ModuleOnStackData F)
    {S T : CoGrothendieck F} (f g : S ⟶ T) (e : f = g)
    (hg : IsIso (E.transition g)) : IsIso (E.transition f) := by
  cases e
  exact hg

/-- All test arrows are Cartesian for a groupoid-valued base. The
groupoid hypothesis is used only for the vertical factor of each arrow. -/
theorem algebraModuleOnStack_isCartesian (C : QuasiCoherentAlgebraOnStack F)
    (hF : ∀ X, IsGroupoid (StackGeometry.Fiber F X)) :
    (algebraModuleOnStack C).IsCartesian := by
  intro T S f
  let v := (CoGrothendieck.ι F S.base).map f.fiber
  let c := CoGrothendieck.cartesianLift T.fiber f.base
  have fac : v ≫ c = f := vertical_cartesianLift F f.base T.fiber f.fiber
  haveI : IsIso f.fiber := by
    letI := hF S.base
    infer_instance
  haveI : IsIso ((algebraModuleOnStack C).transition v) := by
    dsimp only [v]
    rw [algebraModuleOnStack_vertical]
    infer_instance
  haveI : IsIso ((algebraModuleOnStack C).transition c) :=
    algebraModuleOnStack_cartesianLift C f.base T.fiber
  haveI : IsIso ((algebraModuleOnStack C).transition (v ≫ c)) := by
    rw [(algebraModuleOnStack_isCoherent C).2 v c]
    infer_instance
  exact transition_isIso_congr (algebraModuleOnStack C) f (v ≫ c) fac.symm inferInstance

/-- The underlying native module has all required properties over the
original groupoid-valued stack, with no new family or comparison as input. -/
theorem algebraModuleOnStack_properties (C : QuasiCoherentAlgebraOnStack F)
    (hF : ∀ X, IsGroupoid (StackGeometry.Fiber F X)) :
    (algebraModuleOnStack C).IsQuasiCoherent ∧
      (algebraModuleOnStack C).IsCartesian ∧ (algebraModuleOnStack C).IsCoherent :=
  ⟨algebraModuleOnStack_quasiCoherent C,
    algebraModuleOnStack_isCartesian C hF, algebraModuleOnStack_isCoherent C⟩

end SHIGURE.StackQuantities
