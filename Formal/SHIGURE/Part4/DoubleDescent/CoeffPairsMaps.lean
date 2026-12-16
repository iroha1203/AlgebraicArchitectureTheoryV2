import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsFunctor
import Formal.SHIGURE.Part2.Schemes.CoreDescent

/-! # Compatible maps and their local inverses in Definition 10.2 and Theorem 10.3 -/

noncomputable section
namespace SHIGURE.CoeffPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  {D E : Data F f} (m : D ⟶ E)

/-- Extract the squares required by `ofSquares` at the original fiber products.
The first-to-second orientation is that of Part II. -/
theorem squares (i j : ι) :
    (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (((extend F f).map m).hom i) ≫
        (E.overlap i j).hom = (D.overlap i j).hom ≫
        (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (((extend F f).map m).hom j) := by
  rw [← E.toDescentData_overlapIso i j, ← D.toDescentData_overlapIso i j]
  exact ((extend F f).map m).comm _ (pullback.fst (f i) (f j))
    (pullback.snd (f i) (f j)) rfl pullback.condition.symm

/-- Definition 10.2 uses θ from the second chart to the first.
Only the transitions need to be invertible in this square. -/
theorem theta_comm (i j : ι) :
    (D.overlap i j).inv ≫
        (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (((extend F f).map m).hom i) =
      (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (((extend F f).map m).hom j) ≫
        (E.overlap i j).inv := by
  rw [← cancel_mono (E.overlap i j).hom, Category.assoc, squares m i j,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Reconstruction from the original squares in Definition 10.2 recovers
every morphism, including noninvertible ones. -/
theorem ofSquares_squares :
    ofSquares (D := D) (E := E) ((extend F f).map m).hom (squares m) = m :=
  hom_ext fun i => ofSquares_app (D := D) (E := E) ((extend F f).map m).hom (squares m) i

/-- The local inverse criterion of Theorem 10.3 inside the descent category.
The inverse family is compatible on every test by `DescentData.isoMk`. -/
theorem isIso_iff : IsIso m ↔ ∀ i, IsIso (((extend F f).map m).hom i) := by
  constructor
  · intro h i
    exact (descentEvaluation F f i).map_isIso ((extend F f).map m)
  · intro h
    let g := (extend F f).map m
    let e : (extend F f).obj D ≅ (extend F f).obj E :=
      DescentData.isoMk (fun i => by
        letI := h i
        exact asIso (g.hom i)) (by
          intro Y q i j x y hx hy
          exact g.comm q x y hx hy)
    have he : e.hom = g := DescentData.hom_ext fun _ => rfl
    haveI : IsIso g := he ▸ e.isIso_hom
    exact isIso_of_reflects_iso m (extend F f)

/-- The inverse in Theorem 10.3 restricts to the specified inverse
of each component, using the forward implication of `isIso_iff`. -/
theorem inv_app [IsIso m] (i : ι) :
    letI := (isIso_iff m).mp inferInstance i
    ((extend F f).map (inv m)).hom i = inv (((extend F f).map m).hom i) :=
  ((extend F f) ⋙ descentEvaluation F f i).map_inv m

end SHIGURE.CoeffPairs
