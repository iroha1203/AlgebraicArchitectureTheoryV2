import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedContextTransport

/-! # Actual set coefficient/context unit and tower

The original native comparisons generate the same chosen context/scalar cell's
unit and tower. All original model arrows, indices and parameter boundaries are retained.
-/

universe d hd c hc u x b hb
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section ConstantNativeContext
variable {I : Type d} [Category.{hd} I]
  {F G : TheorySemantics.{d,hd,c,hc} I}

/-- The native context/constant-coefficient cell is the canonical right/left unitor pasting. -/
def constantContextNativeCell (t : F ⟶ G) : t ≫ 𝟙 G ≅ 𝟙 F ≫ t :=
  (ρ_ t) ≪≫ (λ_ t).symm

/-- The coefficient-unit square for a constant family is native bicategory coherence. -/
private theorem constantContextNativeUnit (t : F ⟶ G) :
    NativeUnitSquare t (𝟙 F) (𝟙 G) (Iso.refl _) (Iso.refl _) (constantContextNativeCell t) := by
  simp only [NativeUnitSquare, constantContextNativeCell, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- The actual constant-family compositor and the canonical context cell satisfy the native tower. -/
private theorem constantContextNativeTower (t : F ⟶ G) :
    NativeTowerSquare t t t (𝟙 F) (𝟙 F) (𝟙 F) (𝟙 G) (𝟙 G) (𝟙 G)
      (λ_ (𝟙 F)) (λ_ (𝟙 G))
      (constantContextNativeCell t) (constantContextNativeCell t) (constantContextNativeCell t) := by
  dsimp only [NativeTowerSquare, constantContextNativeCell, Iso.trans_hom, Iso.symm_hom]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro i
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp
end ConstantNativeContext

section ActualSetNativeContext
variable {K : Type d} [Category.{hd} K]
  (D : SetTheory.ChosenInterpretations.{u,d,hd,x} K)
  {L : Type b} [Category.{hb} L]

/-- Reuse the actual native chosen-context map already assembled in the completed main family. -/
def setNativeContext {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    (D.models V).toPseudoFunctor' ⟶ (D.models U).toPseudoFunctor' :=
  D.contextCoefficientFamily.map (homOfLE inside).op.toLoc

/-- Constant coefficients generate the actual set-context unit square, without a whole-coherence input. -/
theorem setContextNativeUnit {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (a : L) :
    NativeUnitSquare (setNativeContext D inside)
      ((D.setContextCoefficientFamily L V).map (𝟙 a).toLoc)
      ((D.setContextCoefficientFamily L U).map (𝟙 a).toLoc)
      ((D.setContextCoefficientFamily L V).mapId ⟨a⟩)
      ((D.setContextCoefficientFamily L U).mapId ⟨a⟩)
      (constantContextNativeCell (setNativeContext D inside)) :=
  constantContextNativeUnit (setNativeContext D inside)

/-- The original constant coefficient compositor generates the set-context tower on the same native rows. -/
theorem setContextNativeTower {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {a a' a'' : L} (f : a ⟶ a') (g : a' ⟶ a'') :
    NativeTowerSquare (setNativeContext D inside) (setNativeContext D inside) (setNativeContext D inside)
      ((D.setContextCoefficientFamily L V).map f.toLoc)
      ((D.setContextCoefficientFamily L V).map g.toLoc)
      ((D.setContextCoefficientFamily L V).map (f ≫ g).toLoc)
      ((D.setContextCoefficientFamily L U).map f.toLoc)
      ((D.setContextCoefficientFamily L U).map g.toLoc)
      ((D.setContextCoefficientFamily L U).map (f ≫ g).toLoc)
      ((D.setContextCoefficientFamily L V).mapComp f.toLoc g.toLoc).symm
      ((D.setContextCoefficientFamily L U).mapComp f.toLoc g.toLoc).symm
      (constantContextNativeCell (setNativeContext D inside))
      (constantContextNativeCell (setNativeContext D inside))
      (constantContextNativeCell (setNativeContext D inside)) :=
  constantContextNativeTower (setNativeContext D inside)
end ActualSetNativeContext

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
