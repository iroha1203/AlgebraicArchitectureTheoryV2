import Formal.SHIGURE.Part4.Ariadne.RestoreInverse
import Formal.SHIGURE.Part4.Ariadne.RestoreSection
import Formal.SHIGURE.Part4.Ariadne.SpaceFinite

/-! # The full section formula of Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.Restore
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

variable {H : Frame K R} (e : L.P.Fixed H) [Fintype L.Candidate]
  (y : ∀ d : L.Candidate, R.A d.val.2.1)
  (S : Set L.Candidate) (hy : ∀ d : L.Candidate, d ∉ S → y d = 0)
  (s : Blocks.Section (k := k) (X := scope k L R ∅) (V := G2 k L.P R) (D k L R lin))
  (eq : ∑ d, B k L R lin d (y d) = demand k L R lin e)

/-- The kernel coordinates for the residual fiber in Theorem 11.8. -/
def lifts (s : Blocks.Section (k := k) (X := scope k L R ∅) (V := G2 k L.P R) (D k L R lin))
    (h : residual k L R lin e y ∈ LinearMap.range (D k L R lin)) :
    LinearMap.ker (D k L R lin) ≃ FiberAt k L R lin e y := by
  let f := D k L R lin
  let v := residual k L R lin e y
  exact sectionEquiv k L R f s v h

/-- Theorem 11.8. For a supported tuple satisfying the quotient equation,
each kernel vector gives one repair, with all lifts and operations. -/
def allRepairs (hy : ∀ d : L.Candidate, d ∉ S → y d = 0)
    (s : Blocks.Section (k := k) (X := scope k L R ∅) (V := G2 k L.P R) (D k L R lin))
    (eq : ∑ d, B k L R lin d (y d) = demand k L R lin e) :
    LinearMap.ker (D k L R lin) ≃ WithValues L R (H := H) y S :=
  (lifts k L R lin e y s
    ((residual_iff k L R lin e y).mpr eq)).trans (equivalence k L R lin e y S hy)

/-- The original cochain is the sum of the section value, the
kernel correction, and the named candidate insertions. -/
theorem formula (z : LinearMap.ker (D k L R lin)) :
    (allRepairs k L R lin e y S hy s eq z).val.coord =
      (combine k L R y (s.lift ⟨residual k L R lin e y,
        (residual_iff k L R lin e y).mpr eq⟩ + z.val)).val :=
  realized k L R lin e y S hy (lifts k L R lin e y s
    ((residual_iff k L R lin e y).mpr eq) z)

/-- For finite-dimensional vertex kernels and a finite presentation
the required section can be chosen before any tuple or scope. -/
def chooseSection [∀ x, FiniteDimensional k (R.A x)] (fin : K.IsFinite) :
    Blocks.Section (k := k) (X := scope k L R ∅) (V := G2 k L.P R) (D k L R lin) := by
  letI := global1_finite k L.P R fin
  exact Blocks.finiteColumns (k := k) (X := scope k L R ∅) (V := G2 k L.P R) (D k L R lin)

end SHIGURE.Ariadne.Restore
