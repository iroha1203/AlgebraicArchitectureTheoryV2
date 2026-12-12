import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameAction

/-! # Multiplication on common test frames

## Implementation notes

Apply this to recordedAt on any common test scheme. On a common
refinement use the same intermediate frame for
two consecutive comparisons. The sort label in each action equality
also enforces the actual translation of the sort.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges PolynomialCandidateNativePins

variable {Y : Scheme.{u}} {C : Type (u + 1)} [Category.{u} C]
    (V : C ⥤ TotalCategory (sheafPolynomialDiagramSemantics Y))
    {D E F : C} {n : ℕ}

local notation "L" => Marked.freeModuleSheaf Y n

/-- The identity of the matrix groupoid of Theorem 8.6 sends
every local frame to itself by the unit matrix. -/
theorem recordedAt_identity (p : Points L (V.obj D)) :
    map L (V.map (𝟙 D)) p = frameAction p 1 := by
  rw [V.map_id D, PolynomialCandidateNativePins.map_id, frameAction_one]
  rfl

/-- The actual composite of Theorem 8.6 carries any source frame
to the final frame by the product, with the later factor on the left. -/
theorem recordedAt_product (f : D ⟶ E) (g : E ⟶ F)
    (p : Points L (V.obj D)) (t : Points L (V.obj E)) (w : Points L (V.obj F))
    (G K : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤))
    (left : map L (V.map f) p = frameAction t G)
    (right : map L (V.map g) t = frameAction w K) :
    map L (V.map (f ≫ g)) p = frameAction w (K * G) := by
  rw [V.map_comp f g, PolynomialCandidateNativePins.map_comp, Function.comp_apply, left, frameAction_map, right, frameAction_mul]

/-- Reading the actual composite in the same outer frames gives
exactly that product of GLs, as required by Theorem 8.6. -/
theorem recordedAt_product_unique (f : D ⟶ E) (g : E ⟶ F)
    (p : Points L (V.obj D)) (t : Points L (V.obj E)) (w : Points L (V.obj F))
    (hw : IsIso w.2) (G K U : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤))
    (left : map L (V.map f) p = frameAction t G)
    (right : map L (V.map g) t = frameAction w K)
    (outer : map L (V.map (f ≫ g)) p = frameAction w U) :
    U = K * G :=
  frameAction_injective w hw
    (outer.symm.trans (recordedAt_product V f g p t w G K left right))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
