import Formal.SHIGURE.Part4.Ariadne.ParameterBlockSplit
import Formal.SHIGURE.Part4.Ariadne.BlocksActual

/-! # A local comparison criterion for Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open CategoryTheory Quiver Piece Blocks Symbolic
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
  (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (e : L.P.Fixed H)
variable {P : Type*} [AddCommGroup P] [Module k P]

/-- Compare just the two unsplit differentials, the split and the
affine expression to recover every field of the actual local system. -/
theorem local_eq (v : P) (s : Space.C1 k L.P U R ≃ₗ[k]
    Partition.Private k L O U R × Partition.Public k L O U R)
    (f : Space.C1 k L.P U R →ₗ[k] Space.C2 k L.P U R)
    (a : Space.C0 k L.P U R →ₗ[k] Space.C1 k L.P U R)
    (r : P →ᵃ[k] Space.C2 k L.P U R) (hf : ∀ x, f (a x) = 0)
    (ep : s = Partition.split k L O U R)
    (ef : f = Space.d1 k lin L.P U) (ea : a = Space.d0 k lin L.P U)
    (ey : r v = Space.target k L.P U H e) :
    atValue (X := Partition.Private k L O U R) (Z := Partition.Public k L O U R)
      (V := Space.C2 k L.P U R) (B := Space.C0 k L.P U R) (k := k)
      (ofSplit (E := Space.C1 k L.P U R) s f a (r 0) hf) r.linear v = Blocks.actual k lin L O U H e :=
  specialize_split (k := k) (X := Partition.Private k L O U R)
    (Z := Partition.Public k L O U R) (Y := Space.C2 k L.P U R)
    (B := Space.C0 k L.P U R) (E := Space.C1 k L.P U R)
    v s (Partition.split k L O U R) f (Space.d1 k lin L.P U)
    a (Space.d0 k lin L.P U) r _ hf (Space.d1_d0 k lin L.P U H) ep ef ea ey

end SHIGURE.Ariadne.AffineFamily
