import Formal.SHIGURE.Part4.Ariadne.AssemblyEdgeTest

/-! # Equal endpoint data alone do not glue vertex comparisons -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Blocks Assembly Fiber
universe u
variable (k : Type u) [Field k]

/-- A simultaneous translation of the free vertex at the identity repair. -/
def repeatShift (a : k) : repeatPoint k 0 ⟶ repeatPoint k 0 :=
  (repeatedChart k).put.map
    (show constantLoops (Multiplicative.ofAdd (0 : k)) ⟶
        constantLoops (Multiplicative.ofAdd (0 : k)) from
      { app := fun x => (selection (Multiplicative k)).vertical
          (coordinate x.val (Multiplicative.ofAdd a))
        fixed := fun _ h => False.elim h
        square := fun _ => by
          change Multiplicative.ofAdd a * (1 : Multiplicative k) =
            1 * Multiplicative.ofAdd a
          rw [one_mul, mul_one] })

/-- The two vertex labels must agree even for automorphisms of the same object. -/
theorem repeat_match_iff (a b : k) :
    Match (a := repeatGlue k 0) (b := repeatGlue k 0)
      (fun i => repeatShift k (if i then a else b)) ↔ a = b := by
  constructor
  · intro h
    have he := h true false vertex trivial trivial
    exact congrArg (scalarLabel k vertex) he
  · rintro rfl i j x hi hj
    cases i <;> cases j <;> rfl

/-- Matching and mismatched automorphisms have exactly the same endpoints. -/
theorem repeat_match_test :
    Match (a := repeatGlue k 0) (b := repeatGlue k 0)
      (fun i => repeatShift k (if i then 1 else 1)) ∧
    ¬ Match (a := repeatGlue k 0) (b := repeatGlue k 0)
      (fun i => repeatShift k (if i then 1 else 0)) :=
  ⟨(repeat_match_iff k 1 1).mpr rfl, mt (repeat_match_iff k 1 0).mp one_ne_zero⟩

end SHIGURE.Ariadne.ReferenceExample
