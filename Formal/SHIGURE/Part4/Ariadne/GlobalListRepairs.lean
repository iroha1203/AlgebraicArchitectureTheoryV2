import Formal.SHIGURE.Part4.Ariadne.GlobalListObjects
import Mathlib.Data.Fintype.Sets

/-! # Direct listing of all global repairs for each scope -/

noncomputable section
namespace SHIGURE.Ariadne.GlobalList
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Space
variable [DecidableEq k] [Fintype L.Candidate] (S : Set L.Candidate) [DecidablePred (· ∈ S)]
  (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
  [Fintype (G1 k L.P R)] (ys : List (G2 k L.P R →ₗ[k] k))
  (sy : ∀ y y' : G2 k L.P R, (∀ f ∈ ys, f y = f y') → y = y')
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
  (e : L.P.Fixed H)

/-- Theorem 11.7, step 5. Interpret each surviving correction as
the actual operations and lifts, via the equivalence of Theorem 11.5.
The separating rows certify the finite tests. -/
def repairs (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
    (sy : ∀ y y' : G2 k L.P R, (∀ f ∈ ys, f y = f y') → y = y') :
    ↥(solutions S rows ys lin e) ≃ Repair H L S :=
  (solutionEquiv S rows ys lin e sep sy).trans (repairEquiv H L S).symm

/-- Step 5. The direct enumeration includes every actual repair once,
without any quotient by vertex reidentifications. -/
def enumerate (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
    (sy : ∀ y y' : G2 k L.P R, (∀ f ∈ ys, f y = f y') → y = y') : Fintype (Repair H L S) :=
  Fintype.ofEquiv _ (repairs S rows ys lin e sep sy)

/-- Step 5. The entry associated to a repair is exactly its
correction at every edge of the original global presentation. -/
theorem entry (A : Repair H L S) :
    ((repairs S rows ys lin e sep sy).symm A).val.val = A.coord := rfl

end SHIGURE.Ariadne.GlobalList
