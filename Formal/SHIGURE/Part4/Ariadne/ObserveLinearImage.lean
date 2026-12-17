import Formal.SHIGURE.Part4.Ariadne.ObserveLinearPath

/-! # The image of the locally allowed changes is a subspace -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)
  (k : Type o) [Field k] (M : ∀ x : U.vertices, Module k (R.A x.val))

variable (lin : ∀ (e : Edge V) (he : e ∈ U.edges) (r : k) (z : R.A e.1),
    R.edgeRho e (scale R U k M (U.edge e he).1 r z) =
      scale R U k M (U.edge e he).2 r (R.edgeRho e z))

/-- Multiplying a permitted correction at its targets preserves both
the fixed and the forbidden zero coordinates. -/
def multiply (r : k) (x : permitted L R U A) : permitted L R U A := by
  letI := edgeModule L R U k M
  refine ⟨r • x.val,fun e he => ?_⟩
  letI : Module k (R.A e.val.2.1) := M ⟨_,(U.edge e.val e.property).2⟩
  change r • x.val.val e = 0
  rw [x.property e he,smul_zero]

include lin in
/-- The actual local differential commutes with scalar multiplication. -/
theorem localD_multiply (r : k) (x : permitted L R U A) :
    letI := faceModule L R U k M
    localD L R U A (multiply L R U A k M r x) = r • localD L R U A x := by
  apply Subtype.ext
  funext f
  apply face R U k M lin r
    (Piece.extend (fun e : Edge V => R.A e.2.1) U.edges x.val.val)
    (Piece.extend (fun e : Edge V => R.A e.2.1) U.edges (multiply L R U A k M r x).val.val) _ f
  intro e he
  rw [Piece.extend_mem _ _ he,Piece.extend_mem _ _ he]
  rfl

/-- The same image as in the additive quotient, with its local vector space structure. -/
def image :
    letI := faceModule L R U k M
    Submodule k (LocalKernel.C2 L.P U R) := by
  letI := faceModule L R U k M
  refine { (localD L R U A).range with smul_mem' := ?_ }
  rintro r _ ⟨x,rfl⟩
  exact ⟨_,localD_multiply L R U A k M lin r x⟩

end SHIGURE.Ariadne.Observation
