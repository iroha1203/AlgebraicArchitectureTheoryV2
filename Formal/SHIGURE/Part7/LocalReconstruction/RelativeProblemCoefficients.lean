import Formal.SHIGURE.Part7.LocalReconstruction.RelativeCoefficientTables
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeProblemTables

/-! # The marked equation with varying coefficients (Construction 20.5)

## Implementation notes

Read the coefficient family before asking the endpoint and realization
questions. The chosen mode supplies the fiber categories, possibly with
different names for isomorphic objects. A transported mark uses the
forward endpoint graph and the *backward* realization graph. Its inverse
uses the other two slots. The value comparison refers to the original
typed evaluation questions at both inputs.
-/

noncomputable section

universe b h v u w m k r

namespace SHIGURE.Reconstruction.Relative.Problem

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily Geometry

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  (H : U → RuleData.{r,u} S) [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]

/-- Joint reconstruction including coefficient translations, their units
and their composition comparisons. -/
def withCoefficients : Rows (Σ M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m},
    Specification.{b,h,v,u,w,m,k,r} H M) :=
  (CoefficientFields.tables U).next (tables H)

variable (s : (CoefficientFields.tables.{b,h,w,m} U).Data)
  (t : (tables.{b,h,v,u,w,m,k,r} H ((CoefficientFields.tables U).assemble s)).Data)

local notation "M" => Equiv.toFun (Rows.assemble (CoefficientFields.tables U)) s
local notation "R" => records H M t

/-- The actual mark of a transported record uses exactly these two
ordered composites of the primitive slots, also on disallowed values. -/
theorem mark_entry {a b : U} (τ : a ⟶ b) (c : (R).changes.obj ⟨a⟩)
    (α : ((R).endpoint.app a).obj c ≅ (R).input a) :
    let q := (R).carryIso τ c α
    let β := (((endpoint H M t).2.val a b τ).entries.value c).val
    let ι := (((realization H M t).2.val a b τ).entries.value ⟨PUnit.unit⟩).val
    let F := (s.2.1 a b τ).assemble
    (q.hom, q.inv) = (β.1 ≫ F.map α.hom ≫ ι.2, (ι.1 ≫ F.map α.inv) ≫ β.2) := rfl

/-- Equation (20.2a) on actual table entries at an arbitrary endpoint
identification. The transported output is allowed exactly when the
corresponding target bit holds, irrespective of the source bit. -/
theorem marked_value {a b : U} (τ : a ⟶ b) (c : (R).changes.obj ⟨a⟩)
    (α : ((R).endpoint.app a).obj c ≅ (R).input a)
    (x : (values H M t).1.value a) (y : (values H M t).1.value b)
    (hx : ((values H M t).2.val.2.2 a).graph c
      (Changes.identification _ _ α) x) :
    let A := evaluation H M t
    let z := ((R).changes.map τ.toLoc).toFunctor.obj c
    (((values H M t).2.val.1 a b τ).graph () x y ↔
      ((values H M t).2.val.2.2 b).graph z
        (Changes.identification _ _ ((R).carryIso τ c α)) y) ∧
        (y ∈ A.allowed.obj b ↔ ((values H M t).2.val.2.1 b).value y) := by
  refine ⟨?_, Iff.rfl⟩
  have take := (ValueFields.evaluation_entry R (values H M t) a c _ x).2 hx
  rw [Equiv.symm_apply_apply] at take
  rw [← ValueFields.evaluation_entry, Equiv.symm_apply_apply,
    ValueFields.act_graph, ← take]
  exact iff_of_eq (congrArg (· = y) ((evaluation H M t).natural τ c α).symm)

end SHIGURE.Reconstruction.Relative.Problem
