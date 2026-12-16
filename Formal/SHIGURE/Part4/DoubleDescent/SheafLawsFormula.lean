import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverEquivalence

/-! # Interpreting positive formulas on matching sheaves

The existential and disjunctive cases use the covering sieves of the
relative site. The equivalence below concerns membership of a particular
assignment and works before imposing any Law on the structure.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafLaws
open Copying SheafCover

variable {S : Scheme.{u}} {sig : Signature.{u}} {Γ : List sig.SortType}
variable {C : Scheme.OpenCover.{u} S}

/-- Transport a formula across a structure isomorphism on the same test. -/
theorem formula_iso {A B : Fiber sig S} (e : A ≅ B) (p : Formula sig Γ)
    (U : Over S) (x : (sheafTuple A.carrier Γ).val.obj (op U)) :
    (sheafTupleMap e.hom.onSort Γ).val.app (op U) x ∈
      (B.interpretFormula p).carrier.obj (op U) ↔
      x ∈ (A.interpretFormula p).carrier.obj (op U) := by
  refine ⟨fun h => ?_, e.hom.preservesFormula p (op U) x⟩
  have hx := e.inv.preservesFormula p (op U) _ h
  have hc : (fun s => e.hom.onSort s ≫ e.inv.onSort s) = fun s => 𝟙 (A.carrier s) :=
    congrArg SheafStructure.Hom.onSort e.hom_inv_id
  have he : (sheafTupleMap e.inv.onSort Γ).val.app (op U)
      ((sheafTupleMap e.hom.onSort Γ).val.app (op U) x) = x := by
    change ((sheafTupleMap e.hom.onSort Γ ≫ sheafTupleMap e.inv.onSort Γ).val.app (op U)) x = x
    rw [← sheafTupleMap_comp, hc, sheafTupleMap_id]
    rfl
  exact he ▸ hx

variable (D : Data C sig)

/-- Read an assignment of the matching sheaf on a relative test in a given chart. -/
def inChart (i : C.I₀) (U : Over (C.X i))
    (x : (sheafTuple (D.glue D.coherent).carrier Γ).val.obj (op ((Over.map (C.f i)).obj U))) :
    (sheafTuple (D.chart i).carrier Γ).val.obj (op U) :=
  (sheafTupleMap (D.restrictGlueIso D.coherent i).hom.onSort Γ).val.app (op U) x

/-- A chart reads precisely the formula of the glued structure on its base test. -/
theorem formula_chart (p : Formula sig Γ) (i : C.I₀) (U : Over (C.X i))
    (x : (sheafTuple (D.glue D.coherent).carrier Γ).val.obj (op ((Over.map (C.f i)).obj U))) :
    inChart D i U x ∈ ((D.chart i).interpretFormula p).carrier.obj (op U) ↔
      x ∈ ((D.glue D.coherent).interpretFormula p).carrier.obj (op ((Over.map (C.f i)).obj U)) :=
  (formula_iso (D.restrictGlueIso D.coherent i) p U x).trans
    (mem_restrictFormula_iff (C.f i) (D.glue D.coherent) p U x)

/-- Positive truth is detected on the original charts after pulling the cover
back to an arbitrary test. Local witnesses need not glue to one global witness. -/
theorem formula_iff (p : Formula sig Γ) (U : Over S)
    (x : (sheafTuple (D.glue D.coherent).carrier Γ).val.obj (op U)) :
    x ∈ ((D.glue D.coherent).interpretFormula p).carrier.obj (op U) ↔
      ∀ i, inChart D i (coefficientCoverTest C U i)
        ((sheafTuple (D.glue D.coherent).carrier Γ).val.map (coefficientCoverTestInclusion C U i).op x) ∈
          ((D.chart i).interpretFormula p).carrier.obj (op (coefficientCoverTest C U i)) := by
  constructor
  · intro h i
    exact (formula_chart D p i _ _).mpr
      (((D.glue D.coherent).interpretFormula p).carrier.map (coefficientCoverTestInclusion C U i).op h)
  · intro h
    exact coefficientCoverTest_predicate C U _ (fun i => (formula_chart D p i _ _).mp (h i))

end SHIGURE.SheafLaws
