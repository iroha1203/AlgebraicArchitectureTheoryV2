import Formal.SHIGURE.Part4.Ariadne.SpaceData
import Formal.SHIGURE.Part4.Ariadne.LocalKernelComplex
import Formal.SHIGURE.Part4.Ariadne.ScalarLocal

/-! # The vector spaces underlying the differentials in Theorem 11.7

These use the vertex at the target of each edge, face and script
as in the original relative groups. No global trivialization of the
different vertex kernels is needed.
-/

noncomputable section
namespace SHIGURE.Ariadne.Space
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k] (P U : Closed K) (R : Selection p q X) [∀ x, Module k (R.A x)]

/-- Global relative cochains on vertices. -/
abbrev G0 := ambient k R.A P.vertices

/-- Relative cochains on retained vertices. -/
abbrev C0 := localSpace k R.A P.vertices U.vertices

/-- Global relative cochains on edges. -/
abbrev G1 := ambient k (fun e : Edge V => R.A e.2.1) P.edges

/-- Relative cochains on retained edges. -/
abbrev C1 := localSpace k (fun e : Edge V => R.A e.2.1) P.edges U.edges

/-- Global relative cochains on faces. -/
abbrev G2 := ambient k (fun f : K.F => R.A (K.tgt f)) P.faces

/-- Relative cochains on retained faces. -/
abbrev C2 := localSpace k (fun f : K.F => R.A (K.tgt f)) P.faces U.faces

/-- Global relative cochains on triples. -/
abbrev G3 := ambient k (fun g : K.G => R.A (K.finish g)) P.triples

/-- Relative cochains on retained triples. -/
abbrev C3 := localSpace k (fun g : K.G => R.A (K.finish g)) P.triples U.triples

end SHIGURE.Ariadne.Space
