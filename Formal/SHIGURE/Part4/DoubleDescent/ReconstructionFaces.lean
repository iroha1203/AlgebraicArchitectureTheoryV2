import Formal.SHIGURE.Part4.DoubleDescent.InterchangeOrders

/-! # Comparing restrictions and fixed identifications on both axes

## Implementation notes

The comparison on local objects is specified before descent. Requiring
the two transition squares separately also handles fixed trivializations
of restrictions. No identification of global reconstructions is part of
the input.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type u'} [Category.{v'} E] {H : Type w'} [Category.{t'} H]

namespace Grid
variable {K : Grid C D E H}
  {P : ObjectProperty (Data K.p K.q)} {Q : ObjectProperty (Data K.r K.s)}

/-- Forget the two transition equations, retaining the entire chart family. -/
def localFamily (K : Grid C D E H) (P : ObjectProperty (Data K.p K.q))
    (Q : ObjectProperty (Data K.r K.s)) : K.Checked P Q ⥤ C where
  obj X := X.obj.obj
  map f := f.hom.app

/-- Two maps agreeing on the local family agree everywhere. -/
instance localFaithful : (K.localFamily P Q).Faithful :=
  ⟨fun {_ _ _ _} h => ObjectProperty.hom_ext _ (map_ext h)⟩

/-- Fixed trivializations and comparison isomorphisms with both compatibility squares. -/
def identify {X Y : K.Checked P Q} (e : X.obj.obj ≅ Y.obj.obj)
    (h : K.p.map e.hom ≫ Y.obj.θ.hom = X.obj.θ.hom ≫ K.q.map e.hom)
    (v : K.r.map e.hom ≫ Y.obj.η.hom = X.obj.η.hom ≫ K.s.map e.hom) : X ≅ Y where
  hom := ObjectProperty.homMk ⟨e.hom, h, v⟩
  inv := ObjectProperty.homMk ⟨e.inv,
    (isoMk (A := K.horizontal.obj X.obj) (B := K.horizontal.obj Y.obj) e h).inv.comm,
    (isoMk (A := K.vertical.obj X.obj) (B := K.vertical.obj Y.obj) e v).inv.comm⟩
  hom_inv_id := ObjectProperty.hom_ext _ (map_ext e.hom_inv_id)
  inv_hom_id := ObjectProperty.hom_ext _ (map_ext e.inv_hom_id)

/-- Identification on the family of charts is exactly the original map. -/
theorem identify_hom {X Y : K.Checked P Q} (e : X.obj.obj ≅ Y.obj.obj)
    (h : K.p.map e.hom ≫ Y.obj.θ.hom = X.obj.θ.hom ≫ K.q.map e.hom)
    (v : K.r.map e.hom ≫ Y.obj.η.hom = X.obj.η.hom ≫ K.s.map e.hom) :
    (identify (X := X) (Y := Y) e h v).hom.hom.app = e.hom := rfl

universe a b
variable {A : Type a} [Category.{b} A] (F G : A ⥤ K.Checked P Q)

/-- Lift the standard comparison on the local families to both axes at once. -/
def align (e : F ⋙ K.localFamily P Q ≅ G ⋙ K.localFamily P Q)
    (h : ∀ X, K.p.map (e.hom.app X) ≫ (G.obj X).obj.θ.hom =
      (F.obj X).obj.θ.hom ≫ K.q.map (e.hom.app X))
    (v : ∀ X, K.r.map (e.hom.app X) ≫ (G.obj X).obj.η.hom =
      (F.obj X).obj.η.hom ≫ K.s.map (e.hom.app X)) : F ≅ G :=
  NatIso.ofComponents (fun X => identify (e.app X) (h X) (v X))
    (fun f => (K.localFamily P Q).map_injective (e.hom.naturality f))

end Grid
end SHIGURE.Transition
