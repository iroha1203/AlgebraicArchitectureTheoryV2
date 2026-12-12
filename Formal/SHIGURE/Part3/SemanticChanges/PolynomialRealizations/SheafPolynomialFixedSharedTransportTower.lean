import Formal.SHIGURE.Part3.SemanticChanges.FiberDataIsoConjugation
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerComponent

/-! # Lift the native compositor after two transports and refixes -/

noncomputable section
namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

/-- Compose the inclusion comparisons for two successive coefficient functors. -/
def composeFixedInclusions {A B C X Y Z : Type*}
    [Category* A] [Category* B] [Category* C] [Category* X] [Category* Y] [Category* Z]
    {iA : A ⥤ X} {iB : B ⥤ Y} {iC : C ⥤ Z} {F : X ⥤ Y} {G : Y ⥤ Z}
    {F' : A ⥤ B} {G' : B ⥤ C}
    (f : iA ⋙ F ≅ F' ⋙ iB) (g : iB ⋙ G ≅ G' ⋙ iC) :
    iA ⋙ (F ⋙ G) ≅ (F' ⋙ G') ⋙ iC :=
  Functor.isoWhiskerRight f G ≪≫ Functor.isoWhiskerLeft F' g

/-- A model refix carries a strict target model and an isomorphism over the prescribed datum iso. -/
abbrev FixedDatumLifts {C E : Type*} [Category* C] [Category* E]
    (p : C ⥤ E) {d d' : E} (e : d ≅ d') :=
  ∀ A : p.Fiber d, Σ B : p.Fiber d', {v : A.val ≅ B.val //
    p.map v.hom ≫ eqToHom B.property = eqToHom A.property ≫ e.hom}

/-- Reading one transport and refix in the native category gives its chosen model isomorphism. -/
def transportRefixInclusion {C C' E E' : Type*}
    [Category* C] [Category* C'] [Category* E] [Category* E']
    (p : C ⥤ E) (q : C' ⥤ E') (F : C ⥤ C') (M : E ⥤ E')
    (s : p ⋙ M = F ⋙ q) (d : E) {d' : E'} (e : M.obj d ≅ d')
    (lift : FixedDatumLifts q e) :
    Functor.Fiber.fiberInclusion (p := p) (S := d) ⋙ F ≅
      (transport p q F M s d ⋙ conjugateFiberMaps q e lift) ⋙
        Functor.Fiber.fiberInclusion (p := q) (S := d') :=
  Functor.isoWhiskerLeft (transport p q F M s d) (conjugateFiberInclusion q e lift)

variable {C₀ C₁ C₂ E₀ E₁ E₂ : Type*}
  [Category* C₀] [Category* C₁] [Category* C₂]
  [Category* E₀] [Category* E₁] [Category* E₂]
variable (p₀ : C₀ ⥤ E₀) (p₁ : C₁ ⥤ E₁) (p₂ : C₂ ⥤ E₂)
variable (F : C₀ ⥤ C₁) (G : C₁ ⥤ C₂) (H : C₀ ⥤ C₂)
variable (M : E₀ ⥤ E₁) (N : E₁ ⥤ E₂) (P : E₀ ⥤ E₂)
variable (sF : p₀ ⋙ M = F ⋙ p₁) (sG : p₁ ⋙ N = G ⋙ p₂) (sH : p₀ ⋙ P = H ⋙ p₂)
variable (d₀ : E₀) (d₁ : E₁) (d₂ : E₂)
variable (e : M.obj d₀ ≅ d₁) (e' : N.obj d₁ ≅ d₂) (e'' : P.obj d₀ ≅ d₂)
variable (liftF : FixedDatumLifts p₁ e) (liftG : FixedDatumLifts p₂ e') (liftH : FixedDatumLifts p₂ e'')
variable (native : F ⋙ G ≅ H) (dataTower : (M ⋙ N).obj d₀ ≅ P.obj d₀)
variable (dataSquare : N.map e.hom ≫ e'.hom = dataTower.hom ≫ e''.hom)
variable (nativeSquare : ∀ A : p₀.Fiber d₀,
  p₂.map (native.hom.app A.val) ≫ eqToHom ((transport p₀ p₂ H P sH d₀).obj A).property =
    eqToHom ((transport p₁ p₂ G N sG (M.obj d₀)).obj ((transport p₀ p₁ F M sF d₀).obj A)).property ≫
      dataTower.hom)

/-- The direct and iterated refixes compare in the target strict fiber. The
data square identifies the two paths under the common reduct. -/
def transportRefixTowerComponent (A : p₀.Fiber d₀) :
    ((transport p₁ p₂ G N sG d₁ ⋙ conjugateFiberMaps p₂ e' liftG).obj
      ((transport p₀ p₁ F M sF d₀ ⋙ conjugateFiberMaps p₁ e liftF).obj A)) ≅
    ((transport p₀ p₂ H P sH d₀ ⋙ conjugateFiberMaps p₂ e'' liftH).obj A) := by
  let Af := (transport p₀ p₁ F M sF d₀).obj A
  let B := liftF Af
  let C₀ := (transport p₁ p₂ G N sG (M.obj d₀)).obj Af
  let C₁ := (transport p₁ p₂ G N sG d₁).obj B.1
  let C := liftG C₁
  let D₀ := (transport p₀ p₂ H P sH d₀).obj A
  let D := liftH D₀
  let first : C₀.val ≅ C₁.val := G.mapIso B.2.val
  let tower : C₀.val ≅ D₀.val := native.app A.val
  let left := first ≪≫ C.2.val
  let right := tower ≪≫ D.2.val
  have firstSquare : p₂.map first.hom ≫ eqToHom C₁.property =
      eqToHom C₀.property ≫ N.map e.hom :=
    transport_reduct_square p₁ p₂ G N sG Af B.1 B.2.val.hom e.hom B.2.property
  have leftSquare : p₂.map left.hom ≫ eqToHom C.1.property =
      eqToHom C₀.property ≫ (N.map e.hom ≫ e'.hom) :=
    paste_fixed_squares p₂ C₀ C₁ C.1 first.hom C.2.val.hom
      (N.map e.hom) e'.hom firstSquare C.2.property
  have rightSquare : p₂.map right.hom ≫ eqToHom D.1.property =
      eqToHom C₀.property ≫ (dataTower.hom ≫ e''.hom) :=
    paste_fixed_squares p₂ C₀ D₀ D.1 tower.hom D.2.val.hom
      dataTower.hom e''.hom (nativeSquare A) D.2.property
  exact compareFixedTargets p₂ left right (rightSquare.trans
    ((congrArg (fun a => eqToHom C₀.property ≫ a) dataSquare.symm).trans leftSquare.symm))

/-- Two successive lifted transports retain their original refix comparisons. -/
def transportRefixIteratedInclusion :
    Functor.Fiber.fiberInclusion ⋙ (F ⋙ G) ≅
      ((transport p₀ p₁ F M sF d₀ ⋙ conjugateFiberMaps p₁ e liftF) ⋙
        (transport p₁ p₂ G N sG d₁ ⋙ conjugateFiberMaps p₂ e' liftG)) ⋙
        Functor.Fiber.fiberInclusion :=
  composeFixedInclusions
    (transportRefixInclusion p₀ p₁ F M sF d₀ e liftF)
    (transportRefixInclusion p₁ p₂ G N sG d₁ e' liftG)

/-- The native compositor lifts to a natural isomorphism of strict-fiber functors. -/
def transportRefixTower :
    (transport p₀ p₁ F M sF d₀ ⋙ conjugateFiberMaps p₁ e liftF) ⋙
      (transport p₁ p₂ G N sG d₁ ⋙ conjugateFiberMaps p₂ e' liftG) ≅
    transport p₀ p₂ H P sH d₀ ⋙ conjugateFiberMaps p₂ e'' liftH := by
  let i := transportRefixIteratedInclusion p₀ p₁ p₂ F G M N sF sG d₀ d₁ d₂ e e' liftF liftG
  let k := transportRefixInclusion p₀ p₂ H P sH d₀ e'' liftH
  let n := Functor.isoWhiskerLeft (Functor.Fiber.fiberInclusion (p := p₀) (S := d₀)) native
  refine NatIso.ofComponents
    (transportRefixTowerComponent p₀ p₁ p₂ F G H M N P sF sG sH d₀ d₁ d₂ e e' e''
      liftF liftG liftH native dataTower dataSquare nativeSquare) ?_
  intro A B h
  exact Subtype.ext ((i.symm ≪≫ n ≪≫ k).hom.naturality h)

/-- After the two actual refixes, the fixed compositor reads the native
compositor followed by the direct refix. -/
theorem transportRefixTower_readout (A : p₀.Fiber d₀) :
    let i := transportRefixIteratedInclusion p₀ p₁ p₂ F G M N sF sG d₀ d₁ d₂ e e' liftF liftG
    let k := transportRefixInclusion p₀ p₂ H P sH d₀ e'' liftH
    i.hom.app A ≫ ((transportRefixTower p₀ p₁ p₂ F G H M N P sF sG sH d₀ d₁ d₂ e e' e''
      liftF liftG liftH native dataTower dataSquare nativeSquare).hom.app A).val =
      native.hom.app A.val ≫ k.hom.app A := by
  dsimp only
  let i := (transportRefixIteratedInclusion p₀ p₁ p₂ F G M N sF sG d₀ d₁ d₂ e e' liftF liftG).app A
  let k := (transportRefixInclusion p₀ p₂ H P sH d₀ e'' liftH).app A
  change i.hom ≫ i.inv ≫ native.hom.app A.val ≫ k.hom = _
  exact Iso.hom_inv_id_assoc i _

end SHIGURE.SemanticChanges.NativeFixedReduct
