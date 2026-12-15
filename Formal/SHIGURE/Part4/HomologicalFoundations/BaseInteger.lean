import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective
import Mathlib.Algebra.Homology.Additive

/-!
# Extension by zero and change of coefficients (C.1)

## Implementation notes

The left term of the transitivity triangle uses the grading of the K-projective
cotangent complex. We use the partial inverse of mathlib's `embeddingDownNat`
to compare the terms before and after applying an additive functor. This keeps
the original differentials and avoids a second definition by integer arithmetic.
-/

noncomputable section
namespace SHIGURE.Transitivity

open CategoryTheory HomologicalComplex

universe u
variable {R S : Type u} [Ring R] [Ring S] (G : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
  [G.Additive] (C : ChainComplex (ModuleCat.{u} R) ℕ)

/-- Component of the C.1 comparison at a partial index. Additivity identifies
the two zero objects outside the image of the grading embedding. -/
private def extendMapXIso (i : Option ℕ) :
    extend.X ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C) i ≅
      G.obj (extend.X C i) :=
  match i with
  | some _ => Iso.refl _
  | none => G.mapZeroObject.symm

/-- The components of the C.1 comparison commute with the extended differential
because the additive functor preserves the zero maps at the boundary. -/
private theorem extendMapXIso_comm (i j : Option ℕ) :
    (extendMapXIso G C i).hom ≫ G.map (extend.d C i j) =
      extend.d ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C) i j ≫
        (extendMapXIso G C j).hom := by
  cases i <;> cases j <;> simp [extendMapXIso, extend.d, extend.X]

/-- Compare the two orders of regrading and applying an additive functor.
For C.1 this transports scalar extension to the K-projective cochain model. -/
def extendMapIso :
    ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C).extend
        ComplexShape.embeddingDownNat ≅
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (C.extend ComplexShape.embeddingDownNat) :=
  Hom.isoOfComponents (fun i => extendMapXIso G C (ComplexShape.embeddingDownNat.r i))
    (fun _ _ _ => extendMapXIso_comm G C _ _)

/-- At a represented index, the C.1 comparison is the identity after
identifying the two terms by mathlib's extension isomorphisms. -/
private theorem extendMapXIso_hom {i : Option ℕ} {n : ℕ} (h : i = some n) :
    (extendMapXIso G C i).hom =
      (extend.XIso ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C) h).hom ≫
        G.map (extend.XIso C h).inv := by
  subst i
  simp [extendMapXIso, extend.XIso, extend.X]

/-- Compute the comparison in degree −n for the C.1 base change map,
using the same identification as `Cotangent.cochainXIso`. -/
theorem extendMapIso_hom_f (n : ℕ) :
    (extendMapIso G C).hom.f (-(n : ℤ)) =
      (((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj C).extendXIso
          ComplexShape.embeddingDownNat (i := n) rfl).hom ≫
        G.map (C.extendXIso ComplexShape.embeddingDownNat (i := n) rfl).inv :=
  extendMapXIso_hom G C (ComplexShape.embeddingDownNat.r_eq_some (i := n) rfl)

end SHIGURE.Transitivity
