import Formal.SHIGURE.Part4.DoubleDescent.SheafNerveData

/-! # Transport of the sheaf coefficient equations in Definition 10.4

## Implementation notes

Use the inverse on the initial chart to lift each section on its given
test. This gives the surjectivity needed for the Part II equations on
common lifts. An epimorphism of sheaves alone would give only local
lifts. The remaining steps use the overlap square for arbitrary maps.
-/

namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory Copying Opposite
universe u
variable {S : Scheme.{u}} {C : Scheme.OpenCover.{u} S} {sig : Signature.{u}}

/-- For the coefficient comparisons of Theorem 10.6, the inverse of a
transition isomorphism gives a preimage under `arrow` on every sort and test. -/
private theorem arrow_surjective {A B : Raw C sig} (e : A ≅ B) (s : sig.SortType)
    (i : C.I₀) (U : (Over (C.X i))ᵒᵖ) :
    Function.Surjective (((arrow e.hom s).onChart i).val.app U) := by
  intro x
  refine ⟨((arrow e.inv s).onChart i).val.app U x, ?_⟩
  exact congrArg (fun f : B ⟶ B => ((arrow f s).onChart i).val.app U x) e.inv_hom_id

/-- The change of local identifications in Theorem 10.6 preserves the
unit and cocycle of Definition 10.4 on every common lifted test. -/
theorem transport {A B : Raw C sig} (e : A ≅ B) (h : valid C sig A) : valid C sig B := by
  change (charts A).Coherent at h
  change (charts B).Coherent
  intro s
  constructor
  · intro i T a x
    obtain ⟨y, rfl⟩ := arrow_surjective e s i (op a.test) x
    rw [(arrow e.hom s).commute a a y, (h s).unit a y]
  · intro i j k T a b c x
    obtain ⟨y, rfl⟩ := arrow_surjective e s i (op a.test) x
    rw [(arrow e.hom s).commute a b y, (arrow e.hom s).commute b c,
      (h s).cocycle a b c y, (arrow e.hom s).commute a c y]

end SHIGURE.SheafCover.Nerve
