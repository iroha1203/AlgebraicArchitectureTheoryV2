import Formal.SHIGURE.Part4.Ariadne.AssemblyData

/-! # Generating the representations for a cover in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Assembly
open Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {J : Type l}
variable (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)

/-- Generate one chart before choosing any scope. -/
def generate (U : Closed K) (O : Set (Edge V)) : Chart k L H :=
  ⟨U, O, lin, e, finiteSection k lin L O U H e fin⟩

/-- Generate the local charts of (11.8) from all other occurrences of the edge names. -/
def members (U : J → Closed K) (i : J) : Chart k L H :=
  generate k lin L H e fin (U i) (Partition.external U {i})

/-- The public projection includes every edge shared by two distinct members. -/
theorem members_external (U : J → Closed K) {i j : J} (h : j ≠ i) :
    (members k lin L H e fin U j).U.edges ⊆ (members k lin L H e fin U i).O :=
  fun d hd => (Partition.mem_external_singleton_iff U i d).mpr ⟨j, h, hd⟩

end SHIGURE.Ariadne.Assembly
