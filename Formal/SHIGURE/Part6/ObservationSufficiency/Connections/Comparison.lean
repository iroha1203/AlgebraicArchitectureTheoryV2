import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueEffective
import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Solutions

/-! # Actual overlaps, triple intersections and all comparison arrows

## Implementation notes

Use the interpretation of primitive declarations in Theorem 10.3. The local
realizations are Chapter 10 descent data on the declaration cover. Their
overlap isomorphisms and morphism squares are read directly from the record
of a solution, prior to any reconstruction. The forward equivalence restricts
each interpretation to its own patch, including the original maps on arrows.
-/

universe u v w t

noncomputable section

namespace SHIGURE.SolutionFamily.Declarations

open CategoryTheory DeclFields PrimitiveLocal EvaluatedDescent

variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
  {U : DeclarationContext P} (R : Rules.{u,v,w,t} P C) (K : DeclarationCover U)

/-- Theorem 10.3 in the context direction. The actual restriction is an
equivalence by transport on primitive declarations. -/
def contexts (M : DeclFields.Transport R) :
    DeclFields.Model R U ≌ Inclusion.Data (presheaf R) K.piece :=
  letI := DeclFields.isEquivalence R K M
  (DeclFields.comparison R K).asEquivalence

variable {J V : Type*} [Category J] [Category V] [IsGroupoid V]
  (H : Tests J) (Q : J → ObjectProperty (Inclusion.Data (presheaf R) K.piece))
  (x : J) {j : V ⥤ Core (Inclusion.Data (presheaf R) K.piece)}
  (B : Evaluation (fixed (RealizedLocal.endpoint H Q x) j)) {b : V}

/-- At any declaration, a compatible local solution has all its patch objects
and isomorphisms on common subcontexts. -/
abbrev pieces (y : B.family.obj ⟨b⟩) (d : J) :
    Inclusion.Data (presheaf R) K.piece :=
  y.fst.fst.obj.of.obj d

/-- In particular the identifications satisfy the ordinary cocycle equation
on every triple intersection, with the direction of Definition 10.2. -/
theorem cocycle (y : B.family.obj ⟨b⟩) (d : J) (i l m : K.Index)
    {W : DeclarationContext P} (hi : W ≤ K.piece i) (hl : W ≤ K.piece l) (hm : W ≤ K.piece m) :
    let D := pieces R K H Q x B y d
    (D.iso l m hl hm).hom ≫ (D.iso i l hi hl).hom = (D.iso i m hi hm).hom :=
  (pieces R K H Q x B y d).cocycle i l m hi hl hm

/-- The comparison of two local solutions satisfies the overlap square
on each component, including every named witness. -/
theorem overlap {y y' : B.family.obj ⟨b⟩} (g : y ⟶ y') (d : J) (i l : K.Index)
    {W : DeclarationContext P} (hi : W ≤ K.piece i) (hl : W ≤ K.piece l) :
    let f := g.fst.fst.hom.iso.hom.app d
    ((pieces R K H Q x B y d).iso i l hi hl).hom ≫
      (Inclusion.res (presheaf R) hi).map (f.app i) =
      (Inclusion.res (presheaf R) hl).map (f.app l) ≫
        ((pieces R K H Q x B y' d).iso i l hi hl).hom :=
  (g.fst.fst.hom.iso.hom.app d).comm i l hi hl

variable {W : Type*} [Category W] [IsGroupoid W] (M : DeclFields.Transport R)
  (P₀ : J → ObjectProperty (DeclFields.Model R U))
  (detect : ∀ d X, P₀ d X ↔ Q d ((contexts R K M).functor.obj X))
  (stable : ∀ d {X Y}, (X ≅ Y) → Q d X → Q d Y)
  {i : W ⥤ Core (DeclFields.Model R U)}
  (A : Evaluation (fixed (RealizedLocal.endpoint H P₀ x) i))
  {a : W} (δ : (contexts R K M).functor.core.obj (i.obj a) ≅ j.obj b)
  (f : A.values.obj a → B.values.obj b)
  (k : Local (Discrete.functor (fun y => Discrete.mk (f y)))
    (fun y => y.as ∈ A.allowed.obj a) (fun y => y.as ∈ B.allowed.obj b))
  (z : ∀ (c : (accepts H P₀).FullSubcategory)
      (α : (RealizedLocal.endpoint H P₀ x).obj c ≅ i.obj a),
    let h := locality H (contexts R K M).functor P₀ Q detect stable
    B.read b (h.allowed.obj c) ((RealizedLocal.square h x).app c ≪≫
      (contexts R K M).functor.core.mapIso α ≪≫ δ) = f (A.read a c α))

/-- Global solutions and compatible local solutions with their cocycles
and all comparison arrows form equivalent categories. -/
def gluing : A.family.obj ⟨a⟩ ≌ B.family.obj ⟨b⟩ :=
  Primitive.gluing (contexts R K M).functor H P₀ Q detect stable x A B δ f k z

/-- The forward map sends each declaration of each global solution to its
literal restriction on the indicated patch. -/
theorem gluing_piece (y : A.family.obj ⟨a⟩) (d : J) (l : K.Index) :
    (pieces R K H Q x B
      ((gluing R K H Q x B M P₀ detect stable A δ f k z).functor.obj y) d).obj l =
      (DeclFields.res R (K.subset l)).obj (y.fst.fst.obj.of.obj d) := rfl

/-- On a comparison arrow the very same rule applies component by component. -/
theorem gluing_map {y y' : A.family.obj ⟨a⟩} (g : y ⟶ y') (d : J) (l : K.Index) :
    (((gluing R K H Q x B M P₀ detect stable A δ f k z).functor.map g).fst.fst.hom.iso.hom.app
      d).app l = (DeclFields.res R (K.subset l)).map (g.fst.fst.hom.iso.hom.app d) := rfl

end SHIGURE.SolutionFamily.Declarations
