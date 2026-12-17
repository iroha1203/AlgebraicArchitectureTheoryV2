import Formal.SHIGURE.Part4.Ariadne.SharedTestData
import Mathlib.Data.Fintype.Defs

/-! # Evaluating the finite tests for strict composition in Theorem 11.7 -/

namespace SHIGURE.Ariadne.SharedTest
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
variable [DecidableEq k] (rows : ∀ x, List (R.A x →ₗ[k] k))

/-- Theorem 11.7, step 5. Each occurrence uses the same scope decision.
Read the public correction and test its scalar coordinates for zero. -/
def allowed [Fintype (Candidates C)] (S : Set L.Candidate) [DecidablePred (· ∈ S)]
    (a : ∀ i, (C i).Obj) : Bool :=
  decide (∀ d : Candidates C, d.2.val ∈ S ∨
    (rows d.2.val.val.2.1).all (fun r =>
      decide (r ((a d.1).point.1.val.val.val ⟨d.2.val.val, d.2.property⟩) = 0)) = true)

/-- Step 5. Run the scalar comparisons at every pair of edge occurrences
on the finite closed cover, reading only public values. -/
def edges [Fintype (Edges C)] (a : ∀ i, (C i).Obj) : Bool :=
  decide (∀ d : Edges C, (rows d.2.2.val.2.1).all (fun r =>
    decide (r ((a d.1).point.1.val.val.val ⟨d.2.2.val, d.2.2.property.1⟩) =
      r ((a d.2.1).point.1.val.val.val ⟨d.2.2.val, d.2.2.property.2⟩))) = true)

/-- Step 5. Compare the actual labels on all vertex occurrences. The
test retains distinct labels inducing the same change of edge values. -/
def vertices [Fintype (Vertices C)] (b : ∀ i, Space.C0 k L.P (C i).U R) : Bool :=
  decide (∀ d : Vertices C, (rows d.2.2.val).all (fun r =>
    decide (r ((b d.1).val ⟨d.2.2.val, d.2.2.property.1⟩) =
      r ((b d.2.1).val ⟨d.2.2.val, d.2.2.property.2⟩))) = true)

end SHIGURE.Ariadne.SharedTest
