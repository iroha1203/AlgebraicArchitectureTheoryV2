import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRefine

/-! # Keeping the native structures in a simultaneous refinement -/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Copying

universe u v
variable {S T : Scheme.{u}} {X Y Z : Type u}

variable {I : Type v} [Finite I] (C : I → Scheme.OpenCover.{u} S)
  {σ : I → Signature.{u}}
  (A : ∀ i, SheafStructure (σ i) (Scheme.zariskiTopology.over S))
  (M : ∀ i, (C i).I₀ → Structure (σ i))
  (e : ∀ i j, restrictStructure ((C i).f j) (A i) ≅ constantStructure ((C i).X j) (M i j))

/-- The same native models, with their original carrier bounds, work on
the common chart. Only the coefficient maps are refined. -/
def onCommon (s : (commonCover C).I₀) (i : I) :
    restrictStructure ((commonCover C).f s) (A i) ≅
      constantStructure ((commonCover C).X s) (M i ((commonRefinement C i).s₀ s)) :=
  let r := commonRefinement C i
  let g := r.h₀ s
  let j := r.s₀ s
  eqToIso (congrArg (fun b => restrictStructure b (A i)) (r.w₀ s).symm) ≪≫
    (eqToIso (restrictStructure_comp g ((C i).f j) (A i))).symm ≪≫
    (restrictStructureFunctor (σ i) g).mapIso (e i j) ≪≫
    eqToIso (restrictConstantStructure g (M i j))

/-- Apply the refinement directly to the Chapter 4 splitting property. -/
theorem common_split {T : I → Theory.{u}}
    (F : ∀ i, SheafStructure (T i).signature (Scheme.zariskiTopology.over S))
    (split : ∀ i, IsZariskiSplit (T i) (F i)) :
    ∃ R : Scheme.OpenCover.{u} S, ∀ s : R.I₀, ∀ i, ∃ N : Model (T i),
      Nonempty (restrictStructure (R.f s) (F i) ≅ constantStructure (R.X s) N.obj) := by
  choose D hD using split
  choose N e using hD
  exact ⟨commonCover D, fun s i => ⟨N i ((commonRefinement D i).s₀ s),
    ⟨onCommon D (σ := fun i => (T i).signature) F (fun i j => (N i j).obj)
      (fun i j => (e i j).some) s i⟩⟩⟩

end SHIGURE.ConstSplit
