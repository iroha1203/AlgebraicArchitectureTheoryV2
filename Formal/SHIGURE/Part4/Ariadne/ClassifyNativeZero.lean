import Formal.SHIGURE.Part4.Ariadne.ClassifyNative

/-! # Degree zero of the native complexes in (11.5)

## Implementation notes

For natural-number indexing there is no incoming differential at
zero. Use the canonical isomorphism to the group of cycles and then
remove the universe lift as in the higher degrees.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory

namespace Four
universe u v w t
variable {A : Type u} {B : Type v} {C : Type w} {D : Type t}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  (f : A →+ B) (g : B →+ C) (h : C →+ D)
  (fg : ∀ a, g (f a) = 0) (gh : ∀ b, h (g b) = 0)

/-- Identify degree zero with the kernel of the original first map. -/
def zeroCohomologyEquiv : (bundle f g h fg gh).homology 0 ≃+ f.ker :=
  let K := bundle f g h fg gh
  let e := K.isoHomologyπ₀.symm ≪≫ K.cyclesIsoSc' 0 0 1 (by simp) ((ComplexShape.up ℕ).next_eq' rfl) ≪≫
    (K.sc' 0 0 1).abCyclesIso
  e.addCommGroupIsoToAddEquiv.trans (lowerCycles.{max u v w t} f)

end Four

universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

/-- Degree zero of the scoped mathlib complex gives the stabilizer kernel. -/
def Layout.homologyZeroEquiv (L : Layout K) (H : Frame K R) (S : Set L.Candidate) :
    (L.scopedComplex H S).homology 0 ≃+ L.H0 R S :=
  Four.zeroCohomologyEquiv (L.d0 R S) (L.d1 R S) (L.d2 R) (L.d1_d0 S H) (L.d2_d1 S H)

/-- The relative degree-zero group is also native cohomology. -/
def Layout.fixedZeroEquiv (L : Layout K) (H : Frame K R) :
    (L.P.relative H).homology 0 ≃+ L.fixedH0 R :=
  Four.zeroCohomologyEquiv (L.P.rd0 R) (L.P.rd1 R) (L.P.rd2 R)
    (L.P.rd1_rd0 H) (L.P.rd2_rd1 H)

end SHIGURE.Ariadne
