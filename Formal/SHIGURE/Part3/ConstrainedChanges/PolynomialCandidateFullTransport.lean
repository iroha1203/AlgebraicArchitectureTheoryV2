import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFaithfulTransport

/-! # Lifting coefficient comparisons through fully faithful evaluation

## Implementation notes

Step 4 of Theorem 8.6 recovers every comparison of Definition 8.5 uniquely.
This gives full faithfulness in each fiber. Step 5 specifies the functors
on records and their evaluation squares for arbitrary coefficient maps.
The choice of refinement is part of these functors and must be retained.

For the identity, lift the evaluation square followed by the semantic unit.
For a composite, compare the single evaluation square to the pasting of the
two consecutive squares, using the semantic compositor. Postcomposition
with evaluation is fully faithful, so these lifts are natural isomorphisms
on the given functors. Their images give the two equations needed by
FaithfulTransport to derive both triangles and the pentagon.
-/

universe b h v u w z
noncomputable section

namespace SHIGURE.ConstrainedChanges.FaithfulTransport

open CategoryTheory

variable {C : Type b} [Category.{h} C]

/-- The single and iterated evaluation squares of Theorem 8.6 have the
same semantic target. Full faithfulness from Step 4 lifts their difference
to a comparison whose evaluation followed by the second square is the first. -/
private theorem liftSquare {A B H : Type*} [Category* A] [Category* B] [Category* H]
    {E : B ⥤ H} (full : E.FullyFaithful) (M N : A ⥤ B) {R : A ⥤ H}
    (direct : M ⋙ E ≅ R) (iterated : N ⋙ E ≅ R) (x : A) :
    direct.hom.app x =
      E.map (((full.whiskeringRight A).preimageIso (X := M) (Y := N)
        (direct ≪≫ iterated.symm)).hom.app x) ≫ iterated.hom.app x := by
  change direct.hom.app x = E.map (full.preimage (X := M.obj x) (Y := N.obj x)
    (direct.hom.app x ≫ iterated.inv.app x)) ≫ iterated.hom.app x
  rw [Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Lift the unit and compositor of Theorem 8.6 along the fully faithful
evaluation of Step 4. The specified actions and one-step squares of Step 5
are preserved on all the records and comparisons of Definition 8.5. -/
def ofFullyFaithful (G : Pseudofunctor (LocallyDiscrete C) Cat.{v,u}) (D : C → Cat.{w,z})
    (app : ∀ a, D a ⥤ G.obj ⟨a⟩) (full : ∀ a, (app a).FullyFaithful)
    (map : ∀ {a b : C}, (a ⟶ b) → D a ⥤ D b)
    (naturality : ∀ {a b : C} (f : a ⟶ b),
      map f ⋙ app b ≅ app a ⋙ (G.map f.toLoc).toFunctor) :
    FaithfulTransport G D :=
  let direct {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :=
    naturality (f ≫ g) ≪≫
      Functor.isoWhiskerLeft (app a) (Cat.Hom.toNatIso (G.mapComp f.toLoc g.toLoc))
  let iterated {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :=
    Functor.isoWhiskerLeft (map f) (naturality g) ≪≫
      Functor.isoWhiskerRight (naturality f) (G.map g.toLoc).toFunctor
  { map := map
    app := app
    faithful a := (full a).faithful
    naturality := naturality
    mapId a := ((full a).whiskeringRight (D a)).preimageIso
      (naturality (𝟙 a) ≪≫ Functor.isoWhiskerLeft (app a) (Cat.Hom.toNatIso (G.mapId ⟨a⟩)))
    mapComp {a _ c} f g := ((full c).whiskeringRight (D a)).preimageIso
      (direct f g ≪≫ (iterated f g).symm)
    unit a _ := ((full a).map_preimage _).symm
    composition {_ _ c} f g x :=
      liftSquare (full c) (map (f ≫ g)) (map f ⋙ map g) (direct f g) (iterated f g) x }

end SHIGURE.ConstrainedChanges.FaithfulTransport
