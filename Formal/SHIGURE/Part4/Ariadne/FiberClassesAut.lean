import Formal.SHIGURE.Part4.Ariadne.FiberActualArrows
import Mathlib.CategoryTheory.Endomorphism

/-! # Automorphism groups in the homotopy fiber of Theorem 11.21

## Implementation notes

An automorphism retains its entire label, even though its displacement
vanishes. Reading this label gives a cocycle in degree minus one.
Using the projection to native cohomology then accounts for the incoming
differential, which vanishes because both input complexes are nonnegative.
-/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2}
  (F : C ⟶ D) (k : Object D (F.f 2 δ)) (x : Fiber F k)

/-- Theorem 11.21 API. Every class in degree minus one has at most
one representative since its incoming differential is zero. -/
theorem Cone.project_bottom_injective :
    Function.Injective (project (Cone.complex F) (-1)) := by
  intro a b e
  apply sub_eq_zero.mp
  obtain ⟨z, hz⟩ := (project_zero (Cone.complex F) (-1) (-2) rfl (a - b)).mp
    (by rw [map_sub, e, sub_self])
  apply Subtype.ext
  rw [← hz, show (Cone.complex F).d (-2) (-1) = Cone.diff F (-2) from
    Cone.complex_d F (-2)]
  rfl

/-- Theorem 11.21 API. Stabilizing both coordinates is exactly the
cycle condition for the bottom differential of the cone. -/
theorem loop_iff (a : C.X 0) :
    (x.fst.value = x.fst.value + C.d 0 1 a ∧
      x.iso.hom.label = x.iso.hom.label - F.f 0 a) ↔
    (Cone.complex F).d (-1) (-1 + 1) a = 0 := by
  rw [Cone.complex_d]
  change _ ↔ Cone.bottom F a = 0
  change _ ↔ (F.f 0 a, -C.d 0 1 a) = (0, 0)
  rw [left_eq_add, eq_sub_iff_add_eq, add_eq_left, Prod.mk.injEq, neg_eq_zero, and_comm]

/-- Theorem 11.21 API. Each bottom cocycle supplies the entire
triangle over the specified target, with the given label. -/
def autCocycles : Aut x ≃ Cocycles (Cone.complex F) (-1) :=
  (Groupoid.isoEquivHom x x).trans ((labels F k x x).trans {
    toFun a := ⟨a.val, (loop_iff F k x a.val).mp a.property⟩
    invFun a := ⟨a.val, (loop_iff F k x a.val).mpr a.property⟩
    left_inv _ := rfl
    right_inv _ := rfl })

/-- Theorem 11.21 API. Automorphism multiplication composes in reverse
order, and addition of the underlying labels is commutative. -/
theorem autCocycles_mul (g h : Aut x) :
    autCocycles F k x (g * h) = autCocycles F k x g + autCocycles F k x h := by
  apply Subtype.ext
  exact (labels_comp F k x x h.hom g.hom).trans (add_comm _ _)

/-- Theorem 11.21. At any object of the specified fiber, the group of
automorphisms is the degree minus one cohomology of the mapping cone. -/
def autEquiv : Aut x ≃* Multiplicative ((Cone.complex F).homology (-1)) where
  toEquiv := (autCocycles F k x).trans
    ((Equiv.ofBijective (project (Cone.complex F) (-1))
      ⟨Cone.project_bottom_injective F, project_onto _ _⟩).trans Multiplicative.ofAdd)
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change project (Cone.complex F) (-1) (autCocycles F k x (g * h)) =
      project (Cone.complex F) (-1) (autCocycles F k x g) +
      project (Cone.complex F) (-1) (autCocycles F k x h)
    rw [autCocycles_mul, map_add]

/-- Theorem 11.21 API. The class associated to an automorphism is
represented by its original degree-zero source label. -/
theorem autEquiv_apply (g : Aut x) :
    (autEquiv F k x g).toAdd = project (Cone.complex F) (-1)
      ⟨(labels F k x x g.hom).val, (loop_iff F k x _).mp (labels F k x x g.hom).property⟩ :=
  rfl

end SHIGURE.Ariadne.Recovery
