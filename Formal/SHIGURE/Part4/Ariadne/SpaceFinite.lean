import Formal.SHIGURE.Part4.Ariadne.SpaceTerms

/-! # Finiteness of the vector spaces for local elimination in Theorem 11.7

Use finiteness of generators, with no restriction on the set of
paths of the presentation. The field may be infinite.
-/

noncomputable section
namespace SHIGURE.Ariadne.Space
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}

  (k : Type o) [Field k] (P U : Closed K) (R : Selection p q X)
  [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (h : K.IsFinite)

include h

/-- The relative space on all vertices has finite dimension. -/
theorem global0_finite : FiniteDimensional k (G0 k P R) := by
  letI := h.vertices
  exact ambient_finite k R.A P.vertices

/-- The retained vertices also give a finite-dimensional space. -/
theorem local0_finite : FiniteDimensional k (C0 k P U R) := by
  letI := h.vertices
  exact localSpace_finite k R.A P.vertices U.vertices

/-- The relative space on all edges has finite dimension. -/
theorem global1_finite : FiniteDimensional k (G1 k P R) := by
  letI := h.edges
  exact ambient_finite k (fun e : Edge V => R.A e.2.1) P.edges

/-- The retained edges also give a finite-dimensional space. -/
theorem local1_finite : FiniteDimensional k (C1 k P U R) := by
  letI := h.edges
  exact localSpace_finite k (fun e : Edge V => R.A e.2.1) P.edges U.edges

/-- The relative space on all faces has finite dimension. -/
theorem global2_finite : FiniteDimensional k (G2 k P R) := by
  letI := h.faces
  exact ambient_finite k (fun f : K.F => R.A (K.tgt f)) P.faces

/-- The retained faces also give a finite-dimensional space. -/
theorem local2_finite : FiniteDimensional k (C2 k P U R) := by
  letI := h.faces
  exact localSpace_finite k (fun f : K.F => R.A (K.tgt f)) P.faces U.faces

/-- The relative space on all triples has finite dimension. -/
theorem global3_finite : FiniteDimensional k (G3 k P R) := by
  letI := h.triples
  exact ambient_finite k (fun g : K.G => R.A (K.finish g)) P.triples

/-- The retained triples also give a finite-dimensional space. -/
theorem local3_finite : FiniteDimensional k (C3 k P U R) := by
  letI := h.triples
  exact localSpace_finite k (fun g : K.G => R.A (K.finish g)) P.triples U.triples

end SHIGURE.Ariadne.Space
