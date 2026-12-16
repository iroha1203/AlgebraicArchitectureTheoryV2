import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeExample

/-! # Detecting a collapse of a tensor carrier on any two covers -/

noncomputable section
namespace SHIGURE.TensorAxis.Example
open AlgebraicGeometry CategoryTheory SchemeDescent TensorBridge TensorBridge.Example
  TensorMono.Example
open TensorDecl.Example (presentation)
universe u v w t a b c d
attribute [local instance] flat_member

/-- The comparison reflects invertibility of the collapse after declaration
restriction. Every coefficient cover still detects its difference from
a family of isomorphisms by faithfulness on arrows. -/
theorem family_contrast (K : DeclarationCover context)
    (C : FppfCover.{0,v} (Spec (CommRingCat.of ℤ))) :
    let D := retainedContext (Spec (CommRingCat.of ℤ)) presentation
    let F := D.compare K ⋙ (D.valid K).ι
    IsIso (F.map (𝟙 (model 0))) ∧
      ¬ ∃ e : F.obj (realize (TensorDecl.Example.data (𝟙 line))) ≅
          F.obj (realize (TensorDecl.Example.data 0)), ∀ a, (baseChange K (C.f a)).apply.map (F.map collapse) =
        (baseChange K (C.f a)).apply.map e.hom := by
  intro D F
  refine ⟨inferInstance, ?_⟩
  rintro ⟨e,h⟩
  have p : F.map collapse = e.hom := fppf_hom_ext K C h
  haveI : IsIso (F.map collapse) := by rw [p]; infer_instance
  letI := retained_equiv (Spec (CommRingCat.of ℤ)) K
  exact collapse_not_isIso (isIso_of_reflects_iso _ F)

end SHIGURE.TensorAxis.Example
