import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePullbackFrameAction

/-! # Matrix readout across a change of models

## Implementation notes

The pulled basis is invertible. Transport it through the natural
comparison to read the same matrix on the recovered model.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open SchemeDescent AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges RealizationFamilies.Quotient PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y : Scheme.{u}} {n : ℕ} {A B : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (f : Y ⟶ X)

local notation "L" => Marked.freeModuleSheaf X n

/-- A frame of Definition 8.5 remains a frame over any test scheme. -/
theorem pullbackPoint_isIso (p : Points L A) (hp : IsIso p.2) :
    IsIso (pullbackPoint f n p).2 := by
  change IsIso ((freeModuleSheafPullbackIso f n).inv ≫ (Scheme.Modules.pullback f).map p.2)
  infer_instance

variable {C D : TotalCategory (sheafPolynomialDiagramSemantics Y)}

/-- Transport a pulled frame equation in Theorem 8.6 to the
recovered models by the natural comparison on the given test. -/
theorem compare_frameEquation (m : C ⟶ D) (h : A ⟶ B)
    (i : C ≅ (nativePolynomialPullback f).obj A) (j : D ≅ (nativePolynomialPullback f).obj B)
    (sq : m ≫ j.hom = i.hom ≫ (nativePolynomialPullback f).map h)
    (p : Points L A) (t : Points L B) (G : Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤))
    (eqn : map L h p = frameAction t G) :
    let K := Marked.freeModuleSheaf Y n
    map K m (map K i.inv (pullbackPoint f n p)) =
      frameAction (map K j.inv (pullbackPoint f n t)) (Matrix.GeneralLinearGroup.map f.appTop.hom G) := by
  let K := Marked.freeModuleSheaf Y n
  have e : i.inv ≫ m = (nativePolynomialPullback f).map h ≫ j.inv := by
    apply (cancel_mono j.hom).mp
    rw [Category.assoc, sq, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change map K m (map K i.inv _) = _
  have k := congrFun (congrArg (map K) e) (pullbackPoint f n p)
  rw [map_comp, map_comp, Function.comp_apply, Function.comp_apply,
    pullback_frameEquation f h p t G eqn, frameAction_map] at k
  exact k

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
