import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisBase
import Formal.SHIGURE.Part2.Recovery.LocalLawDescent

/-! # Detecting declaration descent on a coefficient cover in Theorem 10.6

## Implementation notes

Test the equations on the original relative sheaves. Each member of
the open cover preserves the equations by functoriality. Reflection
uses separatedness on the inverse images of the cover on every test,
since a single open immersion need not detect equality of maps.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- The declaration equations in Definition 10.4 persist over any coefficient scheme. -/
theorem valid_baseChange (f : T ⟶ S) (A : (presentation S P).Raw K)
    (h : (presentation S P).valid K A) :
    (presentation T P).valid K ((baseChange K f).move A) := by
  rw [valid_iff_edges] at h ⊢
  constructor
  · intro i s hi
    rw [edge_baseChange, h.1 i s hi, CategoryTheory.Functor.map_id]
    rfl
  · intro i j k s hi hj hk
    rw [edge_baseChange, edge_baseChange, edge_baseChange, ← Functor.map_comp,
      h.2 i j k s hi hj hk]

variable (C : Scheme.OpenCover.{u} S)

/-- In the coefficient-first construction of Theorem 10.6, the restricted declaration
transitions detect both equations even before imposing either on the global family. -/
theorem valid_iff_openCover (A : (presentation S P).Raw K) :
    (presentation S P).valid K A ↔
      ∀ a, (presentation (C.X a) P).valid K ((baseChange K (C.f a)).move A) := by
  refine ⟨fun h a => valid_baseChange K (C.f a) A h, fun h => ?_⟩
  have localTests := fun a => (valid_iff_edges K _).mp (h a)
  apply (valid_iff_edges K A).mpr
  constructor
  · intro i s hi
    apply coefficientCover_sheafMap_ext C
    intro a
    rw [CategoryTheory.Functor.map_id, ← edge_baseChange]
    exact (localTests a).1 i s hi
  · intro i j k s hi hj hk
    apply coefficientCover_sheafMap_ext C
    intro a
    rw [Functor.map_comp, ← edge_baseChange, ← edge_baseChange, ← edge_baseChange]
    exact (localTests a).2 i j k s hi hj hk

/-- All morphisms of raw declaration data in Theorem 10.6 are determined on the cover. -/
theorem baseChange_hom_ext {A B : (presentation S P).Raw K} {m n : A ⟶ B}
    (h : ∀ a, (baseChange K (C.f a)).apply.map m = (baseChange K (C.f a)).apply.map n) :
    m = n := by
  apply Transition.hom_ext
  funext i
  apply restrictStructureMap_openCover_ext C
  intro a
  exact congrArg (fun k => k.app i) (h a)

end SHIGURE.SheafSupport
