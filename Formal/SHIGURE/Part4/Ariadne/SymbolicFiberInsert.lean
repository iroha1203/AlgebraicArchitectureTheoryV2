import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberData
import Formal.SHIGURE.Part4.Ariadne.FiberCoordinate

/-! # The fibers of the generated system in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (s : Blocks.Section S.D) (p : P)

/-- Attach the parameter to the public part, retaining every
internal coordinate. -/
def insert (a : Point (atValue S M p)) : Point (generate S M) :=
  (⟨(a.1.val, p), (relation_iff S M p a.1.val).mpr a.1.property⟩, a.2)

/-- The same insertion before eliminating the private variables. -/
def place (a : Fiber.Solution (atValue S M p)) : Fiber.Solution (generate S M) :=
  ⟨(a.val.1, (a.val.2, p)), (equation_iff S M p _ _).mpr a.property⟩

/-- Theorem 11.11. The value of the generated reconstruction equals
the reconstruction at that parameter, with the *same* section. -/
theorem recover_insert (a : Point (atValue S M p)) :
    recov (generate S M) s (insert S M p a) =
      place S M p (recov (atValue S M p) s a) := by
  have h : residual (generate S M) (insert S M p a).1 =
      residual (atValue S M p) a.1 := Subtype.ext (residual_eq S M p a.1.val)
  exact Subtype.ext (Prod.ext (congrArg (fun r => s.lift r + a.2.val) h) rfl)

/-- The inverse coordinate transform also specializes without a
choice of origin or an initial solution. -/
theorem coord_place (q : Fiber.Solution (atValue S M p)) :
    coord (generate S M) s (place S M p q) =
      insert S M p (coord (atValue S M p) s q) := by
  have h := recover_insert S M s p (coord (atValue S M p) s q)
  rw [recov_coord] at h
  rw [← h, coord_recov]

end SHIGURE.Ariadne.Symbolic
