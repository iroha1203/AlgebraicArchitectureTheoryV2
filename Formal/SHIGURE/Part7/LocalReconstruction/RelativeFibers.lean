import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Reading both legs of a two-fiber product (Theorem 22.5)

The comparison functor is the transport of Construction 8.8. In the middle
category full faithfulness suffices to reflect the square and to reconstruct
the entire gluing isomorphism, including its inverse. The outside functors
recover the two objects and all the comparisons between their components.
The result applies again to the evaluation fiber and to expanded records.

## Implementation notes

In Construction 8.8 a square is an equality of actual composites with a chosen
isomorphism. Full faithfulness supplies unique preimages of those arrows and reflects
their equations. A pullback on sets of isomorphism classes would omit the chosen
identification and its stabilizer.
-/

noncomputable section

universe u v w z r s u' v' w' z' r' s'

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

namespace Pullback

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {M : Type w} [Category.{z} M] {M' : Type w'} [Category.{z'} M']
  {D : Type r} [Category.{s} D] {D' : Type r'} [Category.{s'} D']
  {F : C ⥤ M} {G : D ⥤ M} {F' : C' ⥤ M'} {G' : D' ⥤ M'}
  (L : C ⥤ C') (B : M ⥤ M') (R : D ⥤ D')
  (e : L ⋙ F' ≅ F ⋙ B) (d : R ⋙ G' ≅ G ⋙ B)

/-- The two image components satisfy the local comparison test precisely
when the original pair satisfies the original gluing equation. -/
theorem square_iff [B.Faithful] (x y : CategoricalPullback F G)
    (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    F'.map (L.map f) ≫ ((pullbackMap L B R e d).obj y).iso.hom =
      ((pullbackMap L B R e d).obj x).iso.hom ≫ G'.map (R.map g) ↔
    F.map f ≫ y.iso.hom = x.iso.hom ≫ G.map g := by
  have hl := e.hom.naturality f
  have hr := d.inv.naturality g
  dsimp only [CategoryTheory.Functor.comp_map] at hl hr
  change F'.map (L.map f) ≫ e.hom.app y.fst ≫ B.map y.iso.hom ≫ d.inv.app y.snd =
    (e.hom.app x.fst ≫ B.map x.iso.hom ≫ d.inv.app x.snd) ≫ G'.map (R.map g) ↔ _
  rw [reassoc_of% hl, Category.assoc, Category.assoc, ← hr, cancel_epi,
    ← Category.assoc, ← Category.assoc (B.map x.iso.hom), cancel_mono,
    ← B.map_comp, ← B.map_comp]
  exact B.map_injective.eq_iff

/-- Lift both components of every comparison, with no choice of a
representative in a groupoid of isomorphism classes. -/
def fullyFaithful [L.Full] [L.Faithful] [R.Full] [R.Faithful] [B.Faithful] :
    (pullbackMap L B R e d).FullyFaithful where
  preimage {x y} f :=
    ⟨L.preimage f.fst,R.preimage f.snd,by
      rw [← square_iff L B R e d x y,L.map_preimage,R.map_preimage]
      exact f.w⟩
  map_preimage f := CategoricalPullback.hom_ext (L.map_preimage f.fst) (R.map_preimage f.snd)
  preimage_map f := CategoricalPullback.hom_ext (L.preimage_map f.fst) (R.preimage_map f.snd)

/-- The gluing to reassemble after naming representatives of both endpoints. -/
def glue [B.Full] [B.Faithful] (z : CategoricalPullback F' G')
    {x : C} {y : D} (i : L.obj x ≅ z.fst) (j : R.obj y ≅ z.snd) :
    F.obj x ≅ G.obj y :=
  B.preimageIso ((e.app x).symm ≪≫ F'.mapIso i ≪≫ z.iso ≪≫
    (G'.mapIso j).symm ≪≫ d.app y)

/-- Recover the prescribed identification up to precisely the two supplied
endpoint comparisons. -/
def restore [B.Full] [B.Faithful] (z : CategoricalPullback F' G')
    {x : C} {y : D} (i : L.obj x ≅ z.fst) (j : R.obj y ≅ z.snd) :
    (pullbackMap L B R e d).obj ⟨x,y,glue L B R e d z i j⟩ ≅ z := by
  refine CategoricalPullback.mkIso i j ?_
  rw [pullbackMap_obj_iso]
  simp [glue]

/-- Equivalences of the outside categories and recovery of all middle Hom
sets reconstruct the actual categorical pullback. -/
theorem isEquivalence [L.IsEquivalence] [R.IsEquivalence] [B.Full] [B.Faithful] :
    (pullbackMap L B R e d).IsEquivalence where
  full := (fullyFaithful L B R e d).full
  faithful := (fullyFaithful L B R e d).faithful
  essSurj := ⟨fun z => ⟨_,⟨restore L B R e d z (L.objObjPreimageIso z.fst)
    (R.objObjPreimageIso z.snd)⟩⟩⟩

end Pullback

namespace Endpoint

variable {C : Type u} [Groupoid.{v} C] {C' : Type u'} [Groupoid.{v'} C']
  {M : Type w} [Category.{z} M] {M' : Type w'} [Category.{z'} M']
  {F : C ⥤ M} {F' : C' ⥤ M'}
  (L : C ⥤ C') (B : M ⥤ M') (e : L ⋙ F' ≅ F ⋙ B)
  (a : M) (b : M') (δ : B.obj a ≅ b)

/-- The prescribed comparison of fixed realizations on the second leg. -/
def constant :
    𝟭 (Discrete PUnit.{1}) ⋙ (CategoryTheory.Functor.const _).obj b ≅
      (CategoryTheory.Functor.const _).obj a ⋙ B :=
  NatIso.ofComponents (fun _ => δ.symm) (by intros; simp)

/-- Equation (22.6) on the endpoint, including a change of representative for the mark. -/
theorem fixed_iff [B.Faithful] (x y : EndpointFiber F a) (f : x.fst ⟶ y.fst) :
    F'.map (L.map f) ≫ ((endpointFiberMap L B e a b δ).obj y).iso.hom =
      ((endpointFiberMap L B e a b δ).obj x).iso.hom ↔
      F.map f ≫ y.iso.hom = x.iso.hom := by
  change (L ⋙ F').map f ≫ e.hom.app y.fst ≫ B.map y.iso.hom ≫ δ.hom =
    e.hom.app x.fst ≫ B.map x.iso.hom ≫ δ.hom ↔ _
  rw [← Category.assoc,e.hom.naturality,Category.assoc,cancel_epi,
    ← Category.assoc,cancel_mono,CategoryTheory.Functor.comp_map,← B.map_comp]
  exact B.map_injective.eq_iff

/-- The actual two-fiber comparison reconstructs every fixed identification
and all endpoint-preserving comparisons. -/
theorem isEquivalence [L.IsEquivalence] [B.Full] [B.Faithful] :
    (endpointFiberMap L B e a b δ).IsEquivalence :=
  Pullback.isEquivalence L B (𝟭 (Discrete PUnit.{1})) e (constant B a b δ)

/-- A complete inverse on the actual Hom sets of Construction 8.8. -/
def homEquiv [L.Full] [L.Faithful] [B.Faithful] (x y : EndpointFiber F a) :
    (x ⟶ y) ≃ ((endpointFiberMap L B e a b δ).obj x ⟶
      (endpointFiberMap L B e a b δ).obj y) :=
  (Pullback.fullyFaithful L B (𝟭 (Discrete PUnit.{1})) e (constant B a b δ)).homEquiv (X := x) (Y := y)

/-- The recovered morphism has exactly the original record component. -/
theorem homEquiv_fst [L.Full] [L.Faithful] [B.Faithful] {x y : EndpointFiber F a} (f : x ⟶ y) :
    (homEquiv L B e a b δ x y f).fst = L.map f.fst := rfl

end Endpoint

end SHIGURE.Reconstruction.Relative
