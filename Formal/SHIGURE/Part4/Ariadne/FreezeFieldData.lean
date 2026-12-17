import Formal.SHIGURE.Part4.Ariadne.SpaceGlobal
import Formal.SHIGURE.Part4.Ariadne.FreezeInputInjection

/-! # Vector spaces for the scoped groups in Theorem 11.23 -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} {S T : Set L.Candidate} (i : S ⊆ T) (H : Frame K R)
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The allowed edge cochains with the original additive carrier. -/
def edges (T : Set L.Candidate) : Submodule k R.C1 where
  __ := L.C1 R T
  smul_mem' a _ h := ⟨(Space.G1 k L.P R).smul_mem a h.1,
    fun e he => by rw [Pi.smul_apply, h.2 e he, smul_zero]⟩

/-- Reidentifications satisfying the inverse-image condition of (11.4). -/
def vertices (T : Set L.Candidate) : Submodule k R.C0 where
  __ := L.C0 R T
  smul_mem' a b h := by
    refine ⟨(Space.G0 k L.P R).smul_mem a h.1, ?_⟩
    change R.d0 (a • b) ∈ L.C1 R T
    rw [Scalar.d0_smul k lin]
    exact (edges L (R := R) k T).smul_mem a h.2

/-- The linear vertex differential on the given scope. -/
def vertexD (T : Set L.Candidate) : vertices L k lin T →ₗ[k] edges L (R := R) k T :=
  { L.d0 R T with map_smul' := fun a b => Subtype.ext (Scalar.d0_smul k lin a b.val) }

/-- The linear face equation with the original relative face group. -/
def edgeD (T : Set L.Candidate) : edges L (R := R) k T →ₗ[k] Space.G2 k L.P R :=
  { L.d1 R T with map_smul' := fun a b => Subtype.ext (Scalar.d1_smul k lin K a b.val) }

/-- Enlarging permissions is linear on degree-one cochains. -/
def includeEdges : edges L (R := R) k S →ₗ[k] edges L (R := R) k T :=
  { L.inc1 R i with map_smul' := fun _ _ => rfl }

/-- The degree-two differential is unchanged by the choice of scope. -/
theorem faceD_apply (z : Space.G2 k L.P R) : Space.globalD2 k lin L.P z = L.d2 R z := rfl

end SHIGURE.Ariadne.Freeze
