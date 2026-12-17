import Formal.SHIGURE.Part4.Ariadne.StrictListObjects
import Formal.SHIGURE.Part4.Ariadne.GlobalListRepairs
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Matching each direct solution with its strict entry in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.StrictList
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)
open SharedTest
variable [DecidableEq k] [Fintype J] [DecidableEq J]
  (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
variable [∀ i, Fintype (C i).Obj] [Fintype (Edges C)] [Fintype (Candidates C)]
  [Fintype L.Candidate] [Fintype (Space.G1 k L.P R)]
  (S : Set L.Candidate) [DecidablePred (· ∈ S)]
  (ys : List (Space.G2 k L.P R →ₗ[k] k))
  (sy : ∀ y y' : Space.G2 k L.P R, (∀ f ∈ ys, f y = f y') → y = y')
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
  (e : L.P.Fixed H)
  (out : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))
open Unify

/-- Step 5. The actual two-sided inverse of (11.8) on objects.
Its two directions use the original cover, for any permission scope. -/
def correspondence : Repair H L S ≃ Glue C S where
  toFun := (coordinates C out S).obj
  invFun := (recover C out cover S).obj
  left_inv := CategoryTheory.Functor.congr_obj (coordinates_recover C out cover S)
  right_inv := CategoryTheory.Functor.congr_obj (recover_coordinates C out cover S)

/-- Theorem 11.7, step 5. Match the entries of the two independently
computed finite sets, using the vertex and face bases for the tests. -/
def matchObjects (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
    (sy : ∀ y y' : Space.G2 k L.P R, (∀ f ∈ ys, f y = f y') → y = y') :
    ↥(GlobalList.solutions S rows ys lin e) ≃ ↥(families C rows S) :=
  (GlobalList.repairs S rows ys lin e sep sy).trans
    ((correspondence C S out cover).trans (objectEquiv C rows S sep).symm)

/-- Step 5. Decoding an enumerated family yields exactly its partner
in the direct list, on every original name on every member. -/
theorem match_edge (a : ↥(families C rows S)) (i : J) (d : (C i).U.edges) :
    ((matchObjects C rows S ys lin e out cover sep sy).symm a).val.val d.val =
      ((C i).get.obj (a.val i)).solve.h.val d := by
  let t := objectEquiv C rows S sep a
  change ((recover C out cover S).obj t).coord d.val = _
  have h := correction (C i) ((recover C out cover S).obj t) d
  rw [project_recover] at h
  exact h.symm

end SHIGURE.Ariadne.StrictList
