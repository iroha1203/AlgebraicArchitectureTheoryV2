import Formal.SHIGURE.Part2.Quotient.GenericQuotientActions
import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Quotient.FrameNativeActions

/-! # Actual pullback of quotient torsors

The scheme pullback comparisons transport native group actions and their
local fppf trivializations. These constructions supply the pullback
functors for the quotient of Theorem 6.7.

## Implementation notes

Group comparisons come from the product-preserving slice pullback
functors. Thus iterated base change is compared by its native natural
isomorphism, rather than by equality of the underlying group schemes.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u

/-- The native slice composition comparison preserves the total-space
projection, by the counit identity for the adjunction defining it. -/
theorem schemePullbackComp_fst_fst {S T U : Scheme.{u}} (b : T ⟶ S)
    (f : U ⟶ T) (X : Over S) :
    ((Over.pullbackComp f b).hom.app X).left ≫
      pullback.fst (pullback.snd X.hom b) f ≫ pullback.fst X.hom b =
        pullback.fst X.hom (f ≫ b) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ b))
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj b))
    (Over.mapComp f b).inv X
  have hh := congrArg (fun z => z.left) h
  simpa only [Functor.comp_map, Over.map_obj_left,
    Over.map_map_left, Adjunction.comp_counit_app, Over.comp_left,
    Over.mapPullbackAdj_counit_app, Over.homMk_left, Over.mapComp_inv_app_left,
    Category.id_comp] using hh

/-- Native group objects retain the canonical composition comparison of
slice pullback; this is the group comparison used by quotient pullback. -/
def groupBaseChangeComp {S T U : Scheme.{u}} (G : Grp (Over S))
    (b : T ⟶ S) (f : U ⟶ T) :
    groupBaseChange G (f ≫ b) ≅ groupBaseChange (groupBaseChange G b) f :=
  (Functor.mapGrpNatIso (Over.pullbackComp f b)).app G ≪≫
    (Functor.mapGrpCompIso (F := Over.pullback b) (G := Over.pullback f)).app G

/-- The native identity comparison on a group scheme is the ordinary
identity constraint for slice pullback. -/
def groupBaseChangeId {S : Scheme.{u}} (G : Grp (Over S)) :
    groupBaseChange G (𝟙 S) ≅ G :=
  (Functor.mapGrpNatIso (Over.pullbackId (X := S))).app G ≪≫
    (Functor.mapGrpIdIso (C := Over S)).app G

/-- Restrict an action along a native group homomorphism. The usual
unit and multiplication diagrams discharge both action laws. -/
def RightSchemeAction.restrict {S : Scheme.{u}} {G H : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) (h : H ⟶ G) : RightSchemeAction H X where
  action := (𝟙 X ⊗ₘ h.hom.hom) ≫ a.action
  unit := by
    simp only [tensorHom_comp_tensorHom_assoc,
      Category.comp_id, IsMonHom.one_hom]
    exact a.unit
  assoc := by
    calc
      (α_ X H.X H.X).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫
          (𝟙 X ⊗ₘ h.hom.hom) ≫ a.action =
        (α_ X H.X H.X).hom ≫ (𝟙 X ⊗ₘ (h.hom.hom ⊗ₘ h.hom.hom)) ≫
          (𝟙 X ⊗ₘ MonObj.mul) ≫ a.action := by
            simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id,
              IsMonHom.mul_hom]
      _ = ((𝟙 X ⊗ₘ h.hom.hom) ⊗ₘ h.hom.hom) ≫
          (α_ X G.X G.X).hom ≫ (𝟙 X ⊗ₘ MonObj.mul) ≫ a.action := by
            rw [associator_naturality_assoc]
      _ = ((𝟙 X ⊗ₘ h.hom.hom) ⊗ₘ h.hom.hom) ≫
          (a.action ⊗ₘ 𝟙 G.X) ≫ a.action := by rw [a.assoc]
      _ = (((𝟙 X ⊗ₘ h.hom.hom) ≫ a.action) ⊗ₘ 𝟙 H.X) ≫
          (𝟙 X ⊗ₘ h.hom.hom) ≫ a.action := by
            simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id,
              Category.id_comp]

/-- Actual slice pullback preserves an equivariant scheme isomorphism. -/
def EquivariantIso.baseChange {S T : Scheme.{u}} {G : Grp (Over S)} {X Y : Over S}
    {a : RightSchemeAction G X} {c : RightSchemeAction G Y}
    (e : EquivariantIso a c) (f : T ⟶ S) :
    EquivariantIso (a.baseChange f) (c.baseChange f) where
  iso := (Over.pullback f).mapIso e.iso
  equivariant := by
    change ((Over.pullback f).map e.iso.hom ⊗ₘ 𝟙 _) ≫
      Functor.LaxMonoidal.μ (Over.pullback f) Y G.X ≫
      (Over.pullback f).map c.action =
      (Functor.LaxMonoidal.μ (Over.pullback f) X G.X ≫
      (Over.pullback f).map a.action) ≫ (Over.pullback f).map e.iso.hom
    rw [tensorHom_id, Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp, ← tensorHom_id,
      e.equivariant, Functor.map_comp, Category.assoc]

/-- Restricting both actions preserves every equivariant isomorphism. -/
def EquivariantIso.restrict {S : Scheme.{u}} {G H : Grp (Over S)} {X Y : Over S}
    {a : RightSchemeAction G X} {c : RightSchemeAction G Y}
    (e : EquivariantIso a c) (h : H ⟶ G) :
    EquivariantIso (a.restrict h) (c.restrict h) where
  iso := e.iso
  equivariant := by
    change (e.iso.hom ⊗ₘ 𝟙 H.X) ≫ (𝟙 Y ⊗ₘ h.hom.hom) ≫ c.action =
      ((𝟙 X ⊗ₘ h.hom.hom) ≫ a.action) ≫ e.iso.hom
    have hc : (e.iso.hom ⊗ₘ 𝟙 H.X) ≫ (𝟙 Y ⊗ₘ h.hom.hom) =
        (𝟙 X ⊗ₘ h.hom.hom) ≫ (e.iso.hom ⊗ₘ 𝟙 G.X) := by
      simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, hc, Category.assoc, e.equivariant, Category.assoc]

/-- The canonical scheme pullback comparison also compares the native
actions after transporting the acting group along its canonical comparison. -/
def RightSchemeAction.baseChangeComp {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
    (b : T ⟶ S) (f : U ⟶ T) :
    EquivariantIso (a.baseChange (f ≫ b))
      (((a.baseChange b).baseChange f).restrict (groupBaseChangeComp G b f).hom) where
  iso := (Over.pullbackComp f b).app X
  equivariant := by
    change (((Over.pullbackComp f b).hom.app X) ⊗ₘ 𝟙 _) ≫
      (𝟙 _ ⊗ₘ (Over.pullbackComp f b).hom.app G.X) ≫
      Functor.LaxMonoidal.μ (Over.pullback f) _ _ ≫
      (Over.pullback f).map
        (Functor.LaxMonoidal.μ (Over.pullback b) X G.X ≫
          (Over.pullback b).map a.action) =
      (Functor.LaxMonoidal.μ (Over.pullback (f ≫ b)) X G.X ≫
        (Over.pullback (f ≫ b)).map a.action) ≫
          (Over.pullbackComp f b).hom.app X
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
      Functor.map_comp]
    change (((Over.pullbackComp f b).hom.app X) ⊗ₘ
      (Over.pullbackComp f b).hom.app G.X) ≫
      Functor.LaxMonoidal.μ (Over.pullback b ⋙ Over.pullback f) X G.X ≫
      (Over.pullback b ⋙ Over.pullback f).map a.action = _
    rw [← NatTrans.IsMonoidal.tensor_assoc, ← NatTrans.naturality,
      Category.assoc]

/-- Restriction along a group isomorphism identifies its regular torsors. -/
def regularActionIso {S : Scheme.{u}} {G H : Grp (Over S)} (e : H ≅ G) :
    EquivariantIso (regularAction H) ((regularAction G).restrict e.hom) where
  iso := (Grp.forget _).mapIso e
  equivariant := by
    change (e.hom.hom.hom ⊗ₘ 𝟙 H.X) ≫
      (𝟙 G.X ⊗ₘ e.hom.hom.hom) ≫ MonObj.mul = MonObj.mul ≫ e.hom.hom.hom
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
      IsMonHom.mul_hom]

/-- Pullback and restriction along a group homomorphism commute by the
native tensorator naturality equation. -/
def RightSchemeAction.baseChangeRestrict {S T : Scheme.{u}} {G H : Grp (Over S)}
    {X : Over S} (a : RightSchemeAction G X) (h : H ⟶ G) (f : T ⟶ S) :
    EquivariantIso ((a.restrict h).baseChange f)
      ((a.baseChange f).restrict ((Over.pullback f).mapGrp.map h)) where
  iso := Iso.refl _
  equivariant := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ (Over.pullback f).map h.hom.hom) ≫
      Functor.LaxMonoidal.μ (Over.pullback f) X G.X ≫
      (Over.pullback f).map a.action =
      (Functor.LaxMonoidal.μ (Over.pullback f) X H.X ≫
        (Over.pullback f).map ((𝟙 X ⊗ₘ h.hom.hom) ≫ a.action)) ≫ 𝟙 _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
    rw [id_tensorHom, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.map_comp, ← id_tensorHom]

/-- Repeated restriction is restriction along the composite homomorphism.
The isomorphism retains the identical underlying scheme. -/
def RightSchemeAction.restrictComp {S : Scheme.{u}} {G H K : Grp (Over S)}
    {X : Over S} (a : RightSchemeAction G X) (h : H ⟶ G) (l : K ⟶ H) :
    EquivariantIso ((a.restrict h).restrict l) (a.restrict (l ≫ h)) where
  iso := Iso.refl _
  equivariant := by
    change (𝟙 X ⊗ₘ 𝟙 K.X) ≫ (𝟙 X ⊗ₘ (l.hom.hom ≫ h.hom.hom)) ≫ a.action =
      ((𝟙 X ⊗ₘ l.hom.hom) ≫ (𝟙 X ⊗ₘ h.hom.hom) ≫ a.action) ≫ 𝟙 X
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id,
      tensorHom_comp_tensorHom_assoc]

/-- Intermediate comparison of actions whose acting groups are canonically isomorphic. -/
private structure ActionComparison {S : Scheme.{u}} {G H : Grp (Over S)} {X Y : Over S}
    (a : RightSchemeAction G X) (c : RightSchemeAction H Y) where
  group : G ≅ H
  total : X ≅ Y
  equivariant : (total.hom ⊗ₘ group.hom.hom.hom) ≫ c.action = a.action ≫ total.hom

/-- The identity action comparison preserves the original point actions. -/
private def ActionComparison.refl {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (a : RightSchemeAction G X) : ActionComparison a a where
  group := Iso.refl _
  total := Iso.refl _
  equivariant := by simp

/-- Compose action comparisons while retaining their pointwise compatibility. -/
private def ActionComparison.trans {S : Scheme.{u}} {G H K : Grp (Over S)}
    {X Y Z : Over S} {a : RightSchemeAction G X} {c : RightSchemeAction H Y}
    {d : RightSchemeAction K Z} (e : ActionComparison a c) (l : ActionComparison c d) :
    ActionComparison a d where
  group := e.group ≪≫ l.group
  total := e.total ≪≫ l.total
  equivariant := by
    change ((e.total.hom ≫ l.total.hom) ⊗ₘ
      (e.group.hom.hom.hom ≫ l.group.hom.hom.hom)) ≫ d.action = _
    rw [← tensorHom_comp_tensorHom, Category.assoc, l.equivariant,
      ← Category.assoc, e.equivariant, Category.assoc]
    rfl

/-- Invert an action comparison and its pointwise compatibility. -/
private def ActionComparison.symm {S : Scheme.{u}} {G H : Grp (Over S)}
    {X Y : Over S} {a : RightSchemeAction G X} {c : RightSchemeAction H Y}
    (e : ActionComparison a c) : ActionComparison c a where
  group := e.group.symm
  total := e.total.symm
  equivariant := by
    apply (cancel_mono e.total.hom).mp
    rw [Category.assoc, ← e.equivariant, ← Category.assoc,
      tensorHom_comp_tensorHom]
    have hg : e.group.inv.hom.hom ≫ e.group.hom.hom.hom = 𝟙 H.X :=
      congrArg (fun z => z.hom.hom) e.group.inv_hom_id
    simp only [Iso.symm_hom, hg, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp,
      Category.assoc, Category.comp_id]

/-- An equivariant isomorphism supplies the associated action comparison. -/
private def ActionComparison.ofEquivariant {S : Scheme.{u}} {G : Grp (Over S)}
    {X Y : Over S} {a : RightSchemeAction G X} {c : RightSchemeAction G Y}
    (e : EquivariantIso a c) : ActionComparison a c where
  group := Iso.refl _
  total := e.iso
  equivariant := e.equivariant

/-- Compare the original actions on a regular torsor. -/
private def ActionComparison.regular {S : Scheme.{u}} {G H : Grp (Over S)}
    (e : G ≅ H) : ActionComparison (regularAction G) (regularAction H) where
  group := e
  total := (Grp.forget _).mapIso e
  equivariant := (IsMonHom.mul_hom e.hom.hom.hom).symm

/-- Compare an action with its regular-torsor presentation. -/
private def ActionComparison.toRegular {S : Scheme.{u}} {G H : Grp (Over S)}
    {X : Over S} {a : RightSchemeAction G X}
    (e : ActionComparison a (regularAction H)) : EquivariantIso a (regularAction G) := by
  let c := e.trans (ActionComparison.regular e.group.symm)
  refine ⟨c.total, ?_⟩
  have he : c.group.hom.hom.hom = 𝟙 G.X := by
    change e.group.hom.hom.hom ≫ e.group.inv.hom.hom = 𝟙 G.X
    exact congrArg (fun z => z.hom.hom) e.group.hom_inv_id
  simpa only [he] using c.equivariant

/-- Base change preserves the original action comparison. -/
private def ActionComparison.baseChange {S T : Scheme.{u}} {G H : Grp (Over S)}
    {X Y : Over S} {a : RightSchemeAction G X} {c : RightSchemeAction H Y}
    (e : ActionComparison a c) (f : T ⟶ S) :
    ActionComparison (a.baseChange f) (c.baseChange f) where
  group := (Over.pullback f).mapGrp.mapIso e.group
  total := (Over.pullback f).mapIso e.total
  equivariant := by
    change ((Over.pullback f).map e.total.hom ⊗ₘ
      (Over.pullback f).map e.group.hom.hom.hom) ≫
      Functor.LaxMonoidal.μ (Over.pullback f) Y H.X ≫
      (Over.pullback f).map c.action =
      (Functor.LaxMonoidal.μ (Over.pullback f) X G.X ≫
        (Over.pullback f).map a.action) ≫ (Over.pullback f).map e.total.hom
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← Functor.map_comp,
      e.equivariant, Functor.map_comp, Category.assoc]

/-- Restrict an action comparison to a test scheme. -/
private def ActionComparison.restriction {S : Scheme.{u}} {G H : Grp (Over S)}
    {X : Over S} (a : RightSchemeAction G X) (e : H ≅ G) :
    ActionComparison (a.restrict e.hom) a where
  group := e
  total := Iso.refl _
  equivariant := by change (𝟙 X ⊗ₘ e.hom.hom.hom) ≫ a.action = _ ≫ 𝟙 X; rw [Category.comp_id]; rfl

/-- The native pullback-composition comparison preserves the actions. -/
private def ActionComparison.pullbackComp {S T U : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
    (b : T ⟶ S) (f : U ⟶ T) :
    ActionComparison (a.baseChange (f ≫ b)) ((a.baseChange b).baseChange f) where
  group := groupBaseChangeComp G b f
  total := (Over.pullbackComp f b).app X
  equivariant := by
    have e := (a.baseChangeComp b f).equivariant
    change (_ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ _) ≫ _ = _ at e
    simpa only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp] using e

/-- The native comparison for equal pullback maps preserves the actions. -/
private def ActionComparison.pullbackCongr {S T : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
    {f g : T ⟶ S} (h : f = g) : ActionComparison (a.baseChange f) (a.baseChange g) := by
  subst g
  exact ActionComparison.refl _

/-- Pulling back an action's fppf trivializing cover gives an actual fppf
trivializing cover of the pulled-back action. -/
private theorem action_baseChange_locallyTrivial {S T : Scheme.{u}}
    {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
    (h : ∃ cover : SchemeDescent.FppfCover.{u,u} S, ∀ i,
      Nonempty (EquivariantIso (a.baseChange (cover.f i))
        (regularAction (groupBaseChange G (cover.f i))))) (f : T ⟶ S) :
    ∃ cover : SchemeDescent.FppfCover.{u,u} T, ∀ i,
      Nonempty (EquivariantIso ((a.baseChange f).baseChange (cover.f i))
        (regularAction (groupBaseChange (groupBaseChange G f) (cover.f i)))) := by
  obtain ⟨cover, ht⟩ := h
  refine ⟨cover.pullback₁ f, fun i => ?_⟩
  obtain ⟨e⟩ := ht i
  let d := (cover.pullback₁ f).f i
  let q := cover.pullbackHom f i
  have w : d ≫ f = q ≫ cover.f i := (cover.pullbackHom_map f i).symm
  let c₁ := (ActionComparison.pullbackComp a f d).symm
  let c₂ := ActionComparison.pullbackCongr a w
  let c₃ := ActionComparison.pullbackComp a (cover.f i) q
  let c₄ := (ActionComparison.ofEquivariant e).baseChange q
  exact ⟨(c₁.trans (c₂.trans (c₃.trans c₄))).toRegular⟩

/-- Changing the acting group by a native group isomorphism preserves
fppf local triviality, using the same cover and its pulled-back group isomorphism. -/
private theorem action_restrict_locallyTrivial {S : Scheme.{u}}
    {G H : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
    (h : ∃ cover : SchemeDescent.FppfCover.{u,u} S, ∀ i,
      Nonempty (EquivariantIso (a.baseChange (cover.f i))
        (regularAction (groupBaseChange G (cover.f i))))) (e : H ≅ G) :
    ∃ cover : SchemeDescent.FppfCover.{u,u} S, ∀ i,
      Nonempty (EquivariantIso ((a.restrict e.hom).baseChange (cover.f i))
        (regularAction (groupBaseChange H (cover.f i)))) := by
  obtain ⟨cover, ht⟩ := h
  refine ⟨cover, fun i => ?_⟩
  obtain ⟨l⟩ := ht i
  exact ⟨(((ActionComparison.restriction a e).baseChange (cover.f i)).trans
    (ActionComparison.ofEquivariant l)).toRegular⟩

/-- Pullback of an actual right torsor along an arbitrary scheme map.
The action uses the canonical native group comparison and the trivializing
fppf cover is obtained from the torsor's original cover by actual pullback. -/
def RightTorsor.baseChange {S T U : Scheme.{u}} {G : Grp (Over S)}
    {b : T ⟶ S} (P : RightTorsor G (Over.mk b)) (f : U ⟶ T) :
    RightTorsor G (Over.mk (f ≫ b)) where
  total := schemeOverBaseChange P.total f
  action := (P.action.baseChange f).restrict (groupBaseChangeComp G b f).hom
  locallyTrivial := action_restrict_locallyTrivial (P.action.baseChange f)
    (action_baseChange_locallyTrivial P.action P.locallyTrivial f)
    (groupBaseChangeComp G b f)

/-- The group pullback comparison retains the original group projection. -/
theorem groupBaseChangeComp_projection {S T U : Scheme.{u}} (G : Grp (Over S))
    (b : T ⟶ S) (f : U ⟶ T) :
    (groupBaseChangeComp G b f).hom.hom.hom.left ≫
      pullback.fst (pullback.snd G.X.hom b) f ≫ pullback.fst G.X.hom b =
        pullback.fst G.X.hom (f ≫ b) := by
  change (((Over.pullbackComp f b).hom.app G.X).left ≫ 𝟙 _) ≫ _ ≫ _ = _
  rw [Category.comp_id]
  exact schemePullbackComp_fst_fst b f G.X

/-- Evaluating a restricted action merely applies its native group homomorphism. -/
theorem RightSchemeAction.restrict_points {S : Scheme.{u}} {G H : Grp (Over S)}
    {X V : Over S} (a : RightSchemeAction G X) (h : H ⟶ G)
    (x : V ⟶ X) (g : V ⟶ H.X) :
    CartesianMonoidalCategory.lift x g ≫ (a.restrict h).action =
      CartesianMonoidalCategory.lift x (g ≫ h.hom.hom) ≫ a.action := by
  exact CartesianMonoidalCategory.lift_map_assoc x g (𝟙 X) h.hom.hom a.action |>.trans (by simp)

/-- The actual projection from the pulled-back torsor total space to its
original total space is a scheme morphism over the coefficient base. -/
def RightTorsor.baseChangeProjection {S T U : Scheme.{u}} {G : Grp (Over S)}
    {b : T ⟶ S} (P : RightTorsor G (Over.mk b)) (f : U ⟶ T) :
    (P.baseChange f).totalOverBase ⟶ P.totalOverBase :=
  Over.homMk (pullback.fst P.total.hom f) (by
    change pullback.fst P.total.hom f ≫ (P.total.hom ≫ b) =
      pullback.snd P.total.hom f ≫ (f ≫ b)
    rw [← Category.assoc, pullback.condition, Category.assoc])

/-- On test points over the new base, projecting the pulled-back action
recovers the original action with the original group point. -/
theorem RightTorsor.baseChange_projection_points {S T U : Scheme.{u}} {G : Grp (Over S)}
    {b : T ⟶ S} (P : RightTorsor G (Over.mk b)) (f : U ⟶ T)
    (V : Over U) (x : V ⟶ (P.baseChange f).total)
    (g : V ⟶ (groupBaseChange G (f ≫ b)).X) :
    (CartesianMonoidalCategory.lift x g ≫ (P.baseChange f).action.action).left ≫
      pullback.fst P.total.hom f =
    (CartesianMonoidalCategory.lift
      (((Over.map (f ≫ b)).map x) ≫ P.baseChangeProjection f)
      (groupBaseChangePoints G (f ≫ b) V g) ≫ P.actionOverBase.action).left := by
  rw [show (P.baseChange f).action =
    (P.action.baseChange f).restrict (groupBaseChangeComp G b f).hom from rfl,
    RightSchemeAction.restrict_points]
  let q := g ≫ (groupBaseChangeComp G b f).hom.hom.hom
  have newPoint := congrArg (fun z => z.left)
    (P.action.baseChange_points f V x q)
  have oldPoint := congrArg (fun z => z.left)
    (P.actionOverBase_points ((Over.map f).obj V)
      (schemeOverBaseChangePoints P.total f V x)
      (groupBaseChangePoints (groupBaseChange G b) f V q))
  change (CartesianMonoidalCategory.lift x q ≫ (P.action.baseChange f).action).left ≫
    pullback.fst P.total.hom f = _
  change (CartesianMonoidalCategory.lift x q ≫ (P.action.baseChange f).action).left ≫
    pullback.fst P.total.hom f = _ at newPoint
  have hp : schemeOverBaseChangePoints (groupBaseChange G b).X f V q =
      groupBaseChangePoints (groupBaseChange G b) f V q := by
    apply Over.OverMorphism.ext
    rfl
  simp only [Over.map_map_left, Over.mk_hom] at oldPoint
  simp only [Over.mk_hom] at newPoint
  rw [hp] at newPoint
  rw [newPoint, ← oldPoint]
  simp only [Over.comp_left, Over.map_map_left, Over.lift_left,
    groupBaseChangePoints, schemeOverBaseChangePoints, Over.homMk_left,
    Equiv.coe_fn_mk, RightTorsor.baseChangeProjection]
  have hg : q.left ≫ pullback.fst (pullback.snd G.X.hom b) f ≫
      pullback.fst G.X.hom b = g.left ≫ pullback.fst G.X.hom (f ≫ b) := by
    change (g.left ≫ (groupBaseChangeComp G b f).hom.hom.hom.left) ≫ _ ≫ _ = _
    rw [Category.assoc, groupBaseChangeComp_projection]
  have hg' : (q.left ≫ pullback.fst (groupBaseChange G b).X.hom f) ≫
      pullback.fst G.X.hom b = g.left ≫ pullback.fst G.X.hom (f ≫ b) := hg
  simp only [RightTorsor.totalOverBase, Over.map_obj_hom, Over.mk_hom]
  apply congrArg (fun z => z ≫ P.actionOverBase.action.left)
  apply pullback.hom_ext
  · simp only [pullback.lift_fst]
  · simpa only [pullback.lift_snd] using hg'



end
end SHIGURE.StackGeometry
