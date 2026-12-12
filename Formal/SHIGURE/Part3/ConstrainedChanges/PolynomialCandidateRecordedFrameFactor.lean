import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeFrameRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedFrameProduct

/-! # Factorization in any intermediate frame

## Implementation notes

The intermediate sort must be the image of the starting sort.
Its basis is arbitrary. Both matrices are recovered from the
given arrows using their actions on the chosen frames.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges PolynomialCandidateNativePins

variable {Y : Scheme.{u}} {C : Type (u + 1)} [Groupoid.{u} C]
    (V : C ⥤ TotalCategory (sheafPolynomialDiagramSemantics Y))
    {D E F : C} {n : ℕ}

local notation "L" => Marked.freeModuleSheaf Y n

/-- For Theorem 8.6, extract both matrices of a composite in any
intermediate basis at the translated sort and recover the ordered
product in the outer frames. -/
theorem recordedAt_factor (f : D ⟶ E) (g : E ⟶ F)
    (p : Points L (V.obj D)) (t : Points L (V.obj E)) (w : Points L (V.obj F))
    (hp : IsIso p.2) (ht : IsIso t.2) (hw : IsIso w.2)
    (sortEq : (map L (V.map f) p).1 = t.1)
    (U : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤))
    (outer : map L (V.map (f ≫ g)) p = frameAction w U) :
    ∃ G K : Matrix.GeneralLinearGroup (Fin n) Γ(Y, ⊤),
      map L (V.map f) p = frameAction t G ∧
      map L (V.map g) t = frameAction w K ∧ U = K * G := by
  have first : IsIso (map L (V.map f) p).2 := map_frame_isIso (asIso (V.map f)) p hp
  have second : IsIso (map L (V.map g) t).2 := map_frame_isIso (asIso (V.map g)) t ht
  obtain ⟨G, left, _⟩ := frameAction_existsUnique _ _ first ht sortEq
  have endSort : (map L (V.map g) t).1 = w.1 := by
    have both := outer
    rw [V.map_comp, PolynomialCandidateNativePins.map_comp, Function.comp_apply, left,
      frameAction_map] at both
    have eqn := congrArg Sigma.fst both
    exact eqn
  obtain ⟨K, right, _⟩ := frameAction_existsUnique _ _ second hw endSort
  exact ⟨G, K, left, right, recordedAt_product_unique V f g p t w hw G K U left right outer⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
