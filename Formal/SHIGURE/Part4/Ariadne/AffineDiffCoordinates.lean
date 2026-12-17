import Formal.SHIGURE.Part4.Ariadne.AffineDiffMatrix
import Formal.SHIGURE.Part4.Ariadne.AffineTowerTransport
import Formal.SHIGURE.Part4.Ariadne.ScalarPath
import Formal.SHIGURE.Part4.Ariadne.ScalarScript

/-! # Keeping all coefficient vectors in Theorem 11.13

## Implementation notes

Conjugate the three linear maps by the kernel identifications.
This leaves the original maps available for the restriction to
fixed parts, while allowing matrix entries to be computed from
the input vector space without any dependent coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V)

/-- At each cell use the original projection kernel at its
designated vertex. This includes every parallel edge separately. -/
def arrays {J : Type*} (tgt : J → V) :
    (∀ j : J, (selection L R).A (tgt j)) ≃ₗ[k] (J → A) :=
  LinearEquiv.piCongrRight fun j => line L R (tgt j)

/-- Reading a cochain is just the edge or vertex label used for
the actual operations in (11.11), applied at every index. -/
theorem arrays_apply {J : Type*} (tgt : J → V)
    (a : ∀ j : J, (selection L R).A (tgt j)) (j : J) :
    arrays L R tgt a j = label L R (tgt j) (a j) := rfl

/-- Degree zero of (11.3), retaining all vertex and edge labels. -/
def diff0 : (V → A) →ₗ[k] (Edge V → A) :=
  (arrays L R (fun e : Edge V => e.2.1)).toLinearMap ∘ₗ
    Scalar.vertex k (scalar L R) ∘ₗ (arrays L R id).symm.toLinearMap

/-- Degree one of (11.3) in the original vector space. -/
def diff1 : (Edge V → A) →ₗ[k] (K.F → A) :=
  (arrays L R K.tgt).toLinearMap ∘ₗ Scalar.differential k (scalar L R) K ∘ₗ
    (arrays L R (fun e : Edge V => e.2.1)).symm.toLinearMap

/-- The two script values are compared at the common finish vertex. -/
def diff2 : (K.F → A) →ₗ[k] (K.G → A) :=
  (arrays L R K.finish).toLinearMap ∘ₗ Scalar.face k (scalar L R) K ∘ₗ
    (arrays L R K.tgt).symm.toLinearMap

/-- Compare degree zero before and after reading the labels. -/
theorem diff0_arrays (a : (selection L R).C0) :
    diff0 L R (arrays L R id a) =
      arrays L R (fun e : Edge V => e.2.1) ((selection L R).d0 a) :=
  congrArg (fun h => arrays L R (fun e : Edge V => e.2.1) ((selection L R).d0 h))
    ((arrays L R id).symm_apply_apply a)

/-- Compare degree one on all named edges. -/
theorem diff1_arrays (a : (selection L R).C1) :
    diff1 L R K (arrays L R (fun e : Edge V => e.2.1) a) =
      arrays L R K.tgt ((selection L R).d1 K a) :=
  congrArg (fun h => arrays L R K.tgt ((selection L R).d1 K h))
    ((arrays L R (fun e : Edge V => e.2.1)).symm_apply_apply a)

/-- Compare degree two on all named faces. -/
theorem diff2_arrays (a : (selection L R).C2 K) :
    diff2 L R K (arrays L R K.tgt a) =
      arrays L R K.finish ((selection L R).d2 K a) :=
  congrArg (fun h => arrays L R K.finish ((selection L R).d2 K h))
    ((arrays L R K.tgt).symm_apply_apply a)

end SHIGURE.Ariadne.AffineTower
