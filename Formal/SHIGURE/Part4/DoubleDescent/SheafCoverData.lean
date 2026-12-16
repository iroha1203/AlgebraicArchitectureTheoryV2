import Formal.SHIGURE.Part2.Recovery.CopyingDescent

/-!
# Definition 10.2 for primitive sheaf structures

## Implementation notes

We index the transition by source then target, so the component indexed by
`i j` is the text's θ ji. We use the relative Zariski site from Part II.
This keeps the actual matching sheaf available, including the predicates
and partial values. The unit and triple identity are tested on all lifts to
the charts (equivalently, tests over the respective fiber products).
Morphisms use the squares on the fiber products themselves.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) (sig : Signature.{u})

/-- Primitive structures in the fiber over a scheme. -/
abbrev Fiber (S : Scheme.{u}) := SheafStructure sig (Scheme.zariskiTopology.over S)

/-- Effective descent will be proved for arbitrary coherent gluing data. -/
structure Data extends StructureCharts C sig where
  /-- Test the diagonal and cocycle on every carrier. -/
  coherent : toStructureCharts.Coherent

variable {C sig}

/-- Local arrows need only commute with the transition isomorphisms. -/
structure Hom (A B : Data C sig) where
  /-- A primitive-preserving map on each chart. -/
  app (i : C.I₀) : A.chart i ⟶ B.chart i
  /-- The square is an equality of structure maps on the actual intersection. -/
  comm (i j : C.I₀) :
    (restrictStructureFunctor sig (pullback.fst (C.f i) (C.f j))).map (app i) ≫
        (B.transition i j).hom =
      (A.transition i j).hom ≫
        (restrictStructureFunctor sig (pullback.snd (C.f i) (C.f j))).map (app j)

variable {A B : Data C sig}

/-- A descent morphism is determined on the charts. -/
@[ext] theorem hom_ext {f g : Hom A B} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- The category of overlapping structures, with componentwise composition. -/
instance category : Category (Data C sig) where
  Hom := Hom
  id A := ⟨fun _ => 𝟙 _, by
    intros
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm⟩
  comp f g := ⟨fun i => f.app i ≫ g.app i, by
    intro i j
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
      Category.assoc]⟩
  id_comp f := hom_ext fun _ => Category.id_comp _
  comp_id f := hom_ext fun _ => Category.comp_id _
  assoc f g h := hom_ext fun _ => Category.assoc _ _ _

/-- Read a local structure and its preservation map. -/
def project (i : C.I₀) : Data C sig ⥤ Fiber sig (C.X i) where
  obj A := A.chart i
  map f := f.app i

/-- The square also acts on common lifted tests in Part II. -/
def carrierArrow (f : A ⟶ B) (s : sig.SortType) :
    (A.carrierCharts s).Arrow (B.carrierCharts s) :=
  SheafCharts.Arrow.ofOverlap _ (fun i => (f.app i).onSort s)
    (fun i j => congrArg (fun h => h.onSort s) (f.comm i j))

end SHIGURE.SheafCover
