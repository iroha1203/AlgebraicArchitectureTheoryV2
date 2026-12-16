import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalExample
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalRules

/-! # How substitution changes the application domain in Definition 10.7 -/

noncomputable section
namespace SHIGURE.PrimitiveLocal.Example
open CategoryTheory CategoryTheory.Limits ConstrainedChanges.DiagramStrictificationExamples
universe u v w t i j

/-- The Boolean collapse and identity, kept as an unchecked record. -/
def raw : Record WalkingParallelPair (Type) := ⟨ordinaryDiagram⟩

/-- A nullary read of the raw diagram fails the identification test. -/
theorem not_parameter :
    (raw, fun i => Fin.elim0 i) ∉ (rules tests (fun _ (_ : Type) => True)).domain false :=
  fun h => ordinaryDiagram_left_not_isIso (h.2.2 WalkingParallelPairHom.left trivial)

/-- Substituting the constant path at the first vertex makes both edges
identities. This is a domain calculation before checking any expression. -/
theorem substitution :
    (ULift.up ((Functor.const WalkingParallelPair).obj WalkingParallelPair.zero), fun _ => raw) ∈
      (rules tests (fun _ (_ : Type) => True)).domain true := by
  refine ⟨fun _ => trivial, fun _ _ _ => rfl, fun {x y} f _ => ?_⟩
  change IsIso (ordinaryDiagram.map (𝟙 WalkingParallelPair.zero))
  rw [Functor.map_id]
  infer_instance

end SHIGURE.PrimitiveLocal.Example
