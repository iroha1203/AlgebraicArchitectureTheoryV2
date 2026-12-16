import Formal.SHIGURE.Part4.DoubleDescent.InterchangeGrid

/-! # Two simultaneous transitions and their maps in Definition 10.4

## Implementation notes

Keep both transitions on exactly the same local family. The two
one-direction cocycle conditions can later be imposed on its projections
by a full subcategory, without any change to the morphisms here.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]

namespace Grid
variable (K : Grid C D E H)

/-- The common family and the two transition isomorphisms satisfying (10.1). -/
structure Double where
  /-- Local family indexed in both directions. -/
  obj : C
  /-- Horizontal transitions. -/
  θ : K.p.obj obj ≅ K.q.obj obj
  /-- Vertical transitions. -/
  η : K.r.obj obj ≅ K.s.obj obj
  /-- Compatibility on the common refinement. -/
  mixed : K.Mixed θ η

variable {K}

/-- One family of local maps commuting with both transitions. -/
structure Map (A B : K.Double) where
  /-- The underlying family. -/
  app : A.obj ⟶ B.obj
  /-- Horizontal equation. -/
  hor : K.p.map app ≫ B.θ.hom = A.θ.hom ≫ K.q.map app
  /-- Vertical equation. -/
  ver : K.r.map app ≫ B.η.hom = A.η.hom ≫ K.s.map app

/-- Both equations are properties of the local family. -/
@[ext] theorem map_ext {A B : K.Double} {f g : Map A B} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  congr

/-- All structure maps compatible in the two directions. -/
instance category : Category K.Double where
  Hom := Map
  id A := ⟨𝟙 A.obj, by simp, by simp⟩
  comp f g := ⟨f.app ≫ g.app, by
    rw [K.p.map_comp, K.q.map_comp, Category.assoc, g.hor, ← Category.assoc,
      f.hor, Category.assoc], by
    rw [K.r.map_comp, K.s.map_comp, Category.assoc, g.ver, ← Category.assoc,
      f.ver, Category.assoc]⟩
  id_comp f := map_ext (Category.id_comp f.app)
  comp_id f := map_ext (Category.comp_id f.app)
  assoc f g h := map_ext (Category.assoc f.app g.app h.app)

variable (K)

/-- The horizontal family and its structure maps. -/
def horizontal : K.Double ⥤ Data K.p K.q where
  obj A := ⟨A.obj, A.θ⟩
  map f := ⟨f.app, f.hor⟩

/-- The vertical family and its structure maps. -/
def vertical : K.Double ⥤ Data K.r K.s where
  obj A := ⟨A.obj, A.η⟩
  map f := ⟨f.app, f.ver⟩

/-- Equation (10.1) makes the vertical identification an isomorphism of horizontal data. -/
def lift (A : K.Double) :
    K.left.apply.obj (K.horizontal.obj A) ≅ K.right.apply.obj (K.horizontal.obj A) :=
  isoMk A.η A.mixed

/-- The lifted isomorphism induces the original vertical identification. -/
theorem lift_hom (A : K.Double) : (K.lift A).hom.app = A.η.hom := rfl

end Grid
end SHIGURE.Transition
