import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryNerve
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryCompositionReadout

/-! # Raw state readout of the actual Set faces and degeneracies -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)

/-- Reduce transport between equal total objects to the identity state to read the inserted
degeneracy edge of Theorem 7.7. -/
private theorem statePoint_eqToHom {A B : TotalCategory (semantics I D)} (e : A = B)
    (s : (I.obj A.base).theory.signature.SortType) (x : A.fiber.model.obj.carrier s) :
    statePoint I D (eqToHom e) s x ≍ x := by
  subst B
  rw [eqToHom_refl]
  exact (cast_heq _ _).symm.trans (heq_of_eq (statePoint_id I D A s x))

/-- A face crossing the removed vertex composes the original state maps at
the translated carrier. Heterogeneous equality identifies the target
carrier along the original quotient sort-composition equality. -/
theorem nerveFace_state {n : ℕ} (i : Fin (n + 2)) (X : Nerve I D (n + 1))
    (j k : Fin (n + 1)) (h : j ≤ k) (hji : i.succAbove j ≤ i) (hik : i ≤ i.succAbove k)
    (s : (I.obj (X.of.obj (i.succAbove j)).base).theory.signature.SortType)
    (x : (X.of.obj (i.succAbove j)).fiber.model.obj.carrier s) :
    let f := changeNerveEdge X (i.succAbove j) i hji
    let g := changeNerveEdge X i (i.succAbove k) hik
    statePoint I D (changeNerveEdge ((changeNerveFace _ i).obj X) j k h) s x ≍
      statePoint I D g (indexSort I f.base s) (statePoint I D f s x) := by
  dsimp only
  rw [changeNerveFace_edge_comp (TotalCategory (semantics I D)) i X j k h hji hik]
  exact (cast_heq _ _).symm.trans (heq_of_eq (statePoint_comp I D _ _ s x))

/-- The inserted degeneracy edge reads back the identity on its original
carrier, across the canonical identification of the duplicate endpoints. -/
theorem nerveDegeneracy_state {n : ℕ} (i : Fin (n + 1)) (X : Nerve I D n)
    (s : (I.obj (((changeNerveDegeneracy _ i).obj X).of.obj i.castSucc).base).theory.signature.SortType)
    (x : (((changeNerveDegeneracy _ i).obj X).of.obj i.castSucc).fiber.model.obj.carrier s) :
    statePoint I D (changeNerveEdge ((changeNerveDegeneracy _ i).obj X) i.castSucc i.succ
      (Fin.castSucc_le_succ i)) s x ≍ x := by
  rw [changeNerveDegeneracy_inserted_identity]
  exact statePoint_eqToHom I D _ s x

end SHIGURE.SemanticChanges.NativeSetFixedTheory
