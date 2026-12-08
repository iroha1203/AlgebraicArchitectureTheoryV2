import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport

/-! # Primitive maps in the whole native shared-reduct fiber -/

universe u v w a b c d

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

variable {C : Type u} {D : Type v} {T : Type w}
  [Category.{a} C] [Category.{b} D] [Category.{c} T]
  (source : C ⥤ T) (target : D ⥤ T) (pullback : D ⥤ C)
  (square : target ⋙ 𝟭 T = pullback ⋙ source) (data : T)
  {State : C → D → Type d} (read : ∀ A B, State A B ≃ (A ⟶ pullback.obj B))

/-- Classify all original fiber maps by the native primitive equations and by
the identity on the same whole shared reduct. The existing native fiber
equivalence supplies the identity condition in both directions. -/
def primitiveMapEquiv (A : source.Fiber data) (B : target.Fiber data) :
    {H : State A.val B.val //
      Fixes source A ((transport target source pullback (𝟭 T) square data).obj B)
        (read A.val B.val H)} ≃
      (A ⟶ (transport target source pullback (𝟭 T) square data).obj B) :=
  (Equiv.subtypeEquivOfSubtype (read A.val B.val)).trans
    (homEquiv source A ((transport target source pullback (𝟭 T) square data).obj B)).symm

end SHIGURE.SemanticChanges.NativeFixedReduct
