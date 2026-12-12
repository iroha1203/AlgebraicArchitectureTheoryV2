import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContextRoutes
import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientTowerComponent

/-! # Rooted polynomial coefficient change along supported contexts

## Implementation notes

Construction 7.5 keeps the same shared data on both sides. For Theorem 7.6
the two pullback routes first land over the iterated pullback of that datum.
Faithfulness of the fiber inclusion can detect equality of lifts but cannot
supply a lift of an ambient isomorphism. We therefore transport both models
along the same datum isomorphism from the slice triangle. The two reduct
squares show that conjugating the original comparison fixes the prescribed
datum. This gives the comparison inside the strict fiber on every state map.
-/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

/-- A comparison in the first strict fiber and two refixes over the same
datum isomorphism induce a comparison in the second strict fiber. -/
private def compareThroughRefixes {C E : Type*} [Category* C] [Category* E]
    (p : C ⥤ E) {d d' : E} (e : d ≅ d') {A B : p.Fiber d} {A' B' : p.Fiber d'}
    (χ : A ≅ B) (left : A.val ≅ A'.val) (right : B.val ≅ B'.val)
    (first : p.map left.hom ≫ eqToHom A'.property = eqToHom A.property ≫ e.hom)
    (second : p.map right.hom ≫ eqToHom B'.property = eqToHom B.property ≫ e.hom) :
    A' ≅ B' := by
  let native := (Functor.Fiber.fiberInclusion (p := p) (S := d)).mapIso χ
  have square : p.map native.hom ≫ eqToHom B.property = eqToHom A.property ≫ 𝟙 d := by
    rw [Category.comp_id]
    exact (fixes_iff p A B native.hom).2 χ.hom.property
  refine compareFixedTargets p left (native ≪≫ right) ?_
  exact (paste_fixed_squares p A B B' native.hom right.hom (𝟙 _) e.hom square second).trans
    ((congrArg (fun k => eqToHom A.property ≫ k) (Category.id_comp e.hom)).trans first.symm)

/-- The given comparison of entire routes is preserved when both endpoints
are refixed along the same data isomorphism and the reduct square.
This is the comparison of Construction 7.5 used in Theorem 7.6.
Its lift data are supplied by the common fixed structure of Setting 7.1. -/
def compareRefixedRoutes {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    (p : B ⥤ E) (q : C ⥤ E) (L : B ⥤ C) (square : p ⋙ 𝟭 E = L ⋙ q)
    {d d' : E} (e : d ≅ d')
    (refixB : ∀ M : p.Fiber d, Σ M' : p.Fiber d',
      {i : M.val ≅ M'.val // p.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (refixC : ∀ M : q.Fiber d, Σ M' : q.Fiber d',
      {i : M.val ≅ M'.val // q.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (F : A ⥤ q.Fiber d) (G : A ⥤ p.Fiber d)
    (χ : F ≅ G ⋙ transport p q L (𝟭 E) square d) :
    F ⋙ conjugateFiberMaps q e refixC ≅
      G ⋙ conjugateFiberMaps p e refixB ⋙ transport p q L (𝟭 E) square d' := by
  let left := Functor.isoWhiskerLeft F (conjugateFiberInclusion q e refixC)
  let right := Functor.isoWhiskerLeft G
    (Functor.isoWhiskerRight (conjugateFiberInclusion p e refixB) L)
  let incl := Functor.Fiber.fiberInclusion (p := q) (S := d)
  let read := left.symm ≪≫ Functor.isoWhiskerRight χ incl ≪≫ right
  refine NatIso.ofComponents (fun M => compareThroughRefixes q e (χ.app M)
    (left.app M) (right.app M) (refixC (F.obj M)).2.property
    (transport_reduct_square p q L (𝟭 E) square (G.obj M) (refixB (G.obj M)).1
      (refixB (G.obj M)).2.val.hom e.hom (refixB (G.obj M)).2.property)) ?_
  intro M N H
  exact Subtype.ext (read.hom.naturality H)

/-- Evaluation cancels the first actual refix in the comparison of the two routes. -/
private theorem compareRefixedRoutes_square {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    (p : B ⥤ E) (q : C ⥤ E) (L : B ⥤ C) (square : p ⋙ 𝟭 E = L ⋙ q)
    {d d' : E} (e : d ≅ d')
    (refixB : ∀ M : p.Fiber d, Σ M' : p.Fiber d',
      {i : M.val ≅ M'.val // p.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (refixC : ∀ M : q.Fiber d, Σ M' : q.Fiber d',
      {i : M.val ≅ M'.val // q.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (F : A ⥤ q.Fiber d) (G : A ⥤ p.Fiber d)
    (χ : F ≅ G ⋙ transport p q L (𝟭 E) square d) (M : A) :
    (refixC (F.obj M)).2.val.hom ≫
        ((compareRefixedRoutes p q L square e refixB refixC F G χ).hom.app M).val =
      (Functor.Fiber.fiberInclusion (p := q) (S := d)).map (χ.hom.app M) ≫
        L.map (refixB (G.obj M)).2.val.hom := by
  let left := (refixC (F.obj M)).2.val
  change left.hom ≫ left.inv ≫ ((χ.hom.app M).val ≫ _) = _
  exact Iso.hom_inv_id_assoc left _

/-- Theorem 7.6, API for the mixed comparison of Construction 7.5.
For an equality of the two original functors, the fiber inclusion reads
the comparison as object transport before the last change of fixed datum. -/
theorem compareRefixedRoutes_castSquare {A A₀ B C E : Type*}
    [Category* A] [Category* A₀] [Category* B] [Category* C] [Category* E]
    (p : B ⥤ E) (q : C ⥤ E) (L : B ⥤ C) (square : p ⋙ 𝟭 E = L ⋙ q)
    {d d' : E} (e : d ≅ d')
    (refixB : ∀ M : p.Fiber d, Σ M' : p.Fiber d',
      {i : M.val ≅ M'.val // p.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (refixC : ∀ M : q.Fiber d, Σ M' : q.Fiber d',
      {i : M.val ≅ M'.val // q.map i.hom ≫ eqToHom M'.property = eqToHom M.property ≫ e.hom})
    (R : A ⥤ A₀) (F : A₀ ⥤ q.Fiber d) (G : A ⥤ p.Fiber d)
    (h : R ⋙ F = G ⋙ transport p q L (𝟭 E) square d) (M : A) :
    (Functor.isoWhiskerLeft F (conjugateFiberInclusion q e refixC)).hom.app (R.obj M) ≫
        ((compareRefixedRoutes p q L square e refixB refixC (R ⋙ F) G (eqToIso h)).hom.app M).val =
      eqToHom (congrArg (fun N : q.Fiber d => N.val) (Functor.congr_obj h M)) ≫
        L.map ((Functor.isoWhiskerLeft G (conjugateFiberInclusion p e refixB)).hom.app M) := by
  have read : ∀ {F' G' : A ⥤ q.Fiber d} (a : F' = G'),
      (Functor.Fiber.fiberInclusion (p := q) (S := d)).map ((eqToIso a).hom.app M) =
        eqToHom (congrArg (fun N : q.Fiber d => N.val) (Functor.congr_obj a M)) := by
    intro F' G' a
    cases a
    rfl
  rw [← read h]
  exact compareRefixedRoutes_square p q L square e refixB refixC (R ⋙ F) G (eqToIso h) M

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)
variable {S T : Over X} (f : T ⟶ S)

local notation "restrict[" d "]" => restrictTotal D (data := d) inside
local notation "ambient[" s "]" => polynomialChosenModeContextChange D inside.choose (Comma.left s)
local notation "include[" C "," s "," d "]" =>
  Functor.Fiber.fiberInclusion (p := totalReduct D C (Comma.left s)) (S := d)
local notation "source" => rootedData data S
local notation "target" => rootedData data T
local notation "pulled" => Functor.obj (SharedModels.pullback (CommaMorphism.left f)) source

/-- The actual comparison is natural on every whole original state map
with both theory indices and the strict rooted datum retained. -/
def rootedCoefficientContextIso :=
  compareRefixedRoutes (totalReduct D V T.left) (totalReduct D U T.left)
    ambient[T] (total_reduct_context D inside T.left) (rootedDataMap data f)
    (rebaseTotalPoint D V (rootedDataMap data f)) (rebaseTotalPoint D U (rootedDataMap data f))
    (restrict[source] ⋙ coefficientTotal D U f.left source)
    (coefficientTotal D V f.left source)
    (eqToIso (coefficientTotal_context D inside f.left source))

/-- Reading the actual mixed comparison after the first refix recovers the
ordinary fixed comparison followed by the restricted second refix. -/
theorem rootedCoefficientContext_fixedSquare (A : FixedTotal D V source) :
    type_of% (compareRefixedRoutes_square (totalReduct D V T.left) (totalReduct D U T.left)
      ambient[T] (total_reduct_context D inside T.left) (rootedDataMap data f)
      (rebaseTotalPoint D V (rootedDataMap data f)) (rebaseTotalPoint D U (rootedDataMap data f))
      (restrict[source] ⋙ coefficientTotal D U f.left source)
      (coefficientTotal D V f.left source)
      (eqToIso (coefficientTotal_context D inside f.left source)) A) :=
  compareRefixedRoutes_square (totalReduct D V T.left) (totalReduct D U T.left)
    ambient[T] (total_reduct_context D inside T.left) (rootedDataMap data f)
    (rebaseTotalPoint D V (rootedDataMap data f)) (rebaseTotalPoint D U (rootedDataMap data f))
    (restrict[source] ⋙ coefficientTotal D U f.left source)
    (coefficientTotal D V f.left source)
    (eqToIso (coefficientTotal_context D inside f.left source)) A

end SHIGURE.PolynomialRealizations.FixedShared
