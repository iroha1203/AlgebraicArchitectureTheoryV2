import Formal.SHIGURE.Part4.Ariadne.RecodeCover

/-! # Changing the input bases of the projection kernels in Theorem 11.7

## Implementation notes

The bases here belong to the original groups at the vertices. They may
change even if there are no private edges. Every cochain entry is expanded
at its own target, before any splitting into public and private supports.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recode
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Module
variable {I I' I'' : V → Type*}
  (b : ∀ x, Basis (I x) k (R.A x)) (b' : ∀ x, Basis (I' x) k (R.A x))
  (b'' : ∀ x, Basis (I'' x) k (R.A x))

/-- Transport the coefficients at a single vertex through the actual kernel. -/
def convertAt (x : V) : (I x →₀ k) ≃ₗ[k] (I' x →₀ k) :=
  (b x).repr.symm.trans (b' x).repr

/-- The represented kernel element is unchanged. -/
theorem read_convert (x : V) (z : I x →₀ k) :
    (b' x).repr.symm (convertAt b b' x z) = (b x).repr.symm z :=
  (b' x).repr.symm_apply_apply _

/-- An actual kernel element has the expected new coefficients. -/
theorem convert_repr (x : V) (z : R.A x) :
    convertAt b b' x ((b x).repr z) = (b' x).repr z :=
  congrArg (b' x).repr ((b x).repr.symm_apply_apply z)

/-- Any intermediate basis cancels. -/
theorem convert_comp (x : V) (z : I x →₀ k) :
    convertAt b' b'' x (convertAt b b' x z) = convertAt b b'' x z :=
  congrArg (b'' x).repr (read_convert b b' x z)

/-- The actual inclusion into fiber automorphisms commutes with basis change. -/
theorem convert_vertical (x : V) (z : I x →₀ k) :
    R.vertical ((b' x).repr.symm (convertAt b b' x z)) =
      R.vertical ((b x).repr.symm z) := by rw [read_convert]

/-- Transport between projection kernels in the input coordinates. -/
def transportAt (e : Edge V) (z : I e.1 →₀ k) : I e.2.1 →₀ k :=
  (b e.2.1).repr (R.edgeRho e ((b e.1).repr.symm z))

/-- Changes at the two ends of an edge intertwine the given transport. -/
theorem convert_transport (e : Edge V) (z : I e.1 →₀ k) :
    convertAt b b' e.2.1 (transportAt b e z) =
      transportAt b' e (convertAt b b' e.1 z) := by
  unfold transportAt
  rw [convert_repr, read_convert]

/-- The same rule converts the primitive defect on each face. -/
theorem convert_defect (H : Frame K R) (f : K.F) :
    convertAt b b' (K.tgt f) ((b (K.tgt f)).repr (H.delta f)) =
      (b' (K.tgt f)).repr (H.delta f) :=
  convert_repr b b' _ _

end SHIGURE.Ariadne.Recode
