import Formal.SHIGURE.Part4.Ariadne.ObserveLinearData

/-! # Scalar transport along the two retained paths -/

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

include lin in
/-- Only edge coordinates on the path need respect the local scalar action. -/
theorem path {x y : V} (r : k) (a b : R.C1)
    (h : ∀ e (he : e ∈ U.edges), b e = scale R U k M (U.edge e he).2 r (a e))
    (p : Path x y) (hp : Along U.edges p) (hy : y ∈ U.vertices) :
    R.T b p = scale R U k M hy r (R.T a p) := by
  induction p with
  | nil =>
    letI : Module k (R.A x) := M ⟨x,hy⟩
    rw [R.T_nil,R.T_nil]
    exact (smul_zero r).symm
  | @cons y z a' e ih =>
    letI : Module k (R.A z) := M ⟨z,hy⟩
    rw [Selection.T,Selection.T,ih hp.1 (U.edge _ hp.2).1,lin _ hp.2,h _ hp.2]
    exact (smul_add r _ _).symm

include lin in
/-- The edge differential on any retained face respects the local scalar action. -/
theorem face (r : k) (a b : R.C1)
    (h : ∀ e (he : e ∈ U.edges), b e = scale R U k M (U.edge e he).2 r (a e))
    (f : U.faces) :
    R.d1 K b f.val =
      scale R U k M (U.face f.val f.property).2.1 r (R.d1 K a f.val) := by
  obtain ⟨_,ht,hl,hr⟩ := U.face f.val f.property
  letI : Module k (R.A (K.tgt f.val)) := M ⟨_,ht⟩
  rw [R.d1_face,R.d1_face,path R U k M lin r a b h _ hl ht,path R U k M lin r a b h _ hr ht]
  exact (smul_sub r _ _).symm

end SHIGURE.Ariadne.Observation
