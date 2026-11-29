import Formal.SHIGURE.Part2.Quotient.SchemeSmoothness
import Mathlib.CategoryTheory.Monoidal.Grp_
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Native group schemes and locally trivial right torsors

Actual pullback of native group objects transports right actions.
Smoothness and surjectivity follow from fppf-local trivializations.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section

universe u

/-- A right action of the native group scheme on an actual base scheme.
Only the usual multiplication and unit identities are primitive data. -/
structure RightSchemeAction {S : Scheme.{u}} (G : Grp (Over S)) (X : Over S) where
  action : X ⊗ G.X ⟶ X
  unit : (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) ≫ action = 𝟙 X
  assoc : (α_ X G.X G.X).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫ action =
    (action ⊗ₘ 𝟙 G.X) ≫ action

/-- Equivariant isomorphisms of the actual action schemes over their base. -/
structure EquivariantIso {S : Scheme.{u}} {G : Grp (Over S)} {X Y : Over S}
    (a : RightSchemeAction G X) (b : RightSchemeAction G Y) where
  iso : X ≅ Y
  equivariant : (iso.hom ⊗ₘ 𝟙 G.X) ≫ b.action = a.action ≫ iso.hom

/-- Base change of a native group scheme uses actual scheme pullbacks. -/
def groupBaseChange {S T : Scheme.{u}} (G : Grp (Over S)) (f : T ⟶ S) :
    Grp (Over T) := (Over.pullback f).mapGrp.obj G

/-- Base change of the acted-on scheme, with its original structural map. -/
def schemeOverBaseChange {S T : Scheme.{u}} (X : Over S) (f : T ⟶ S) : Over T :=
  Over.mk (pullback.snd X.hom f)

/-- Lax monoidal functors transport the right action unit identity. -/
private theorem map_action_unit {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    (M X : C) [MonObj M] (a : X ⊗ M ⟶ X)
    (h : (ρ_ X).inv ≫ (𝟙 X ⊗ₘ MonObj.one) ≫ a = 𝟙 X) :
    (ρ_ (F.obj X)).inv ≫
      (𝟙 (F.obj X) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map MonObj.one)) ≫
      Functor.LaxMonoidal.μ F X M ≫ F.map a = 𝟙 (F.obj X) := by
  have h' : (X ◁ MonObj.one) ≫ a = (ρ_ X).hom := by
    apply (cancel_epi (ρ_ X).inv).mp
    simpa only [id_tensorHom, Iso.inv_hom_id] using h
  rw [id_tensorHom, whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp,
    h', ← Functor.LaxMonoidal.right_unitality, Iso.inv_hom_id]

/-- Lax monoidal functors transport the multiplication identity of a right action. -/
private theorem map_action_assoc {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    (M X : C) [MonObj M] (a : X ⊗ M ⟶ X)
    (h : (α_ X M M).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫ a =
      (a ⊗ₘ 𝟙 M) ≫ a) :
    (α_ (F.obj X) (F.obj M) (F.obj M)).hom ≫
      (𝟙 (F.obj X) ⊗ₘ (Functor.LaxMonoidal.μ F M M ≫ F.map MonObj.mul)) ≫
      Functor.LaxMonoidal.μ F X M ≫ F.map a =
      ((Functor.LaxMonoidal.μ F X M ≫ F.map a) ⊗ₘ 𝟙 (F.obj M)) ≫
        Functor.LaxMonoidal.μ F X M ≫ F.map a := by
  simp only [id_tensorHom, tensorHom_id] at h ⊢
  simp only [whiskerLeft_comp, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.LaxMonoidal.associativity_assoc,
    ← F.map_comp, ← F.map_comp, h, F.map_comp,
    ← Functor.LaxMonoidal.μ_natural_left_assoc]
  simp only [comp_whiskerRight, Category.assoc]

/-- Base change of an action transports its multiplication diagram along
native scheme pullback comparisons. -/
def RightSchemeAction.baseChange {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) (f : T ⟶ S) :
    RightSchemeAction (groupBaseChange G f) (schemeOverBaseChange X f) where
  action := Functor.LaxMonoidal.μ (Over.pullback f) X G.X ≫ (Over.pullback f).map a.action
  unit := map_action_unit (Over.pullback f) G.X X a.action a.unit
  assoc := map_action_assoc (Over.pullback f) G.X X a.action a.assoc

/-- The right unit identity in an arbitrary native monoid object. -/
private theorem regular_unit {C : Type*} [Category C] [MonoidalCategory C]
    (M : C) [MonObj M] :
    (ρ_ M).inv ≫ (𝟙 M ⊗ₘ MonObj.one) ≫ MonObj.mul = 𝟙 M := by
  rw [id_tensorHom, MonObj.mul_one, Iso.inv_hom_id]

/-- The associativity identity in an arbitrary native monoid object. -/
private theorem regular_assoc {C : Type*} [Category C] [MonoidalCategory C]
    (M : C) [MonObj M] :
    (α_ M M M).hom ≫ (𝟙 M ⊗ₘ MonObj.mul) ≫ MonObj.mul =
      (MonObj.mul ⊗ₘ 𝟙 M) ≫ MonObj.mul := by
  rw [id_tensorHom, tensorHom_id]
  exact (MonObj.mul_assoc M).symm

/-- The group acting on itself on the right is the trivial torsor action. -/
def regularAction {S : Scheme.{u}} (G : Grp (Over S)) : RightSchemeAction G G.X where
  action := MonObj.mul
  unit := regular_unit G.X
  assoc := regular_assoc G.X

/-- A right torsor in Theorem 6.7 is an actual scheme and right action
which becomes equivariantly trivial on an fppf cover. The cover is a
property witness; no global choice of a frame is part of an object. -/
structure RightTorsor {S : Scheme.{u}} (G : Grp (Over S)) (T : Over S) where
  total : Over T.left
  action : RightSchemeAction (groupBaseChange G T.hom) total
  locallyTrivial : ∃ cover : SchemeDescent.FppfCover.{u,u} T.left, ∀ i,
    Nonempty (EquivariantIso (action.baseChange (cover.f i))
      (regularAction (groupBaseChange (groupBaseChange G T.hom) (cover.f i))))

/-- Torsor isomorphisms preserve both the structure map and the right action. -/
abbrev RightTorsor.Iso {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P Q : RightTorsor G T) := EquivariantIso P.action Q.action

/-- Smooth group schemes give smooth torsor projections by fppf locality,
not by storing smoothness as part of a torsor. -/
theorem RightTorsor.smooth_projection {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) [Smooth G.X.hom] : Smooth P.total.hom := by
  obtain ⟨cover, ht⟩ := P.locallyTrivial
  apply (smooth_iff_fppfPullback P.total.hom cover).mpr
  intro i
  obtain ⟨e⟩ := ht i
  let H := groupBaseChange (groupBaseChange G T.hom) (cover.f i)
  haveI : Smooth H.X.hom := by
    change Smooth (pullback.snd (pullback.snd G.X.hom T.hom) (cover.f i))
    infer_instance
  haveI : IsIso e.iso.hom.left := (Over.forget _).map_isIso e.iso.hom
  have he : e.iso.hom.left ≫ H.X.hom = pullback.snd P.total.hom (cover.f i) := e.iso.hom.w
  rw [← he]
  infer_instance

/-- The unit section makes the structure map of every native group scheme surjective. -/
theorem native_group_surjective {S : Scheme.{u}} (G : Grp (Over S)) :
    Surjective G.X.hom := by
  refine ⟨fun s => ⟨(MonObj.one : 𝟙_ (Over S) ⟶ G.X).left s, ?_⟩⟩
  exact congrArg (fun f : S ⟶ S => f s) (MonObj.one : 𝟙_ (Over S) ⟶ G.X).w

/-- The fppf local triviality in the definition implies point-surjectivity
of a torsor projection. -/
theorem RightTorsor.surjective_projection {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}
    (P : RightTorsor G T) : Surjective P.total.hom := by
  obtain ⟨cover, ht⟩ := P.locallyTrivial
  refine ⟨fun t => ?_⟩
  obtain ⟨v, hv⟩ := cover.covers t
  obtain ⟨e⟩ := ht (cover.idx t)
  let H := groupBaseChange (groupBaseChange G T.hom) (cover.f (cover.idx t))
  obtain ⟨h, hh⟩ := (native_group_surjective H).1 v
  let q := e.iso.inv.left h
  refine ⟨pullback.fst P.total.hom (cover.f (cover.idx t)) q, ?_⟩
  have hq : pullback.snd P.total.hom (cover.f (cover.idx t)) q = v := by
    exact (congrArg (fun f => f h) e.iso.inv.w).trans hh
  calc
    P.total.hom (pullback.fst P.total.hom (cover.f (cover.idx t)) q) =
      cover.f (cover.idx t) (pullback.snd P.total.hom (cover.f (cover.idx t)) q) :=
        congrArg (fun f : pullback P.total.hom (cover.f (cover.idx t)) ⟶ T.left => f q)
          (pullback.condition (f := P.total.hom) (g := cover.f (cover.idx t)))
    _ = t := by rw [hq]; exact hv

end

end SHIGURE.StackGeometry
