import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapRawFreeSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-! # Actual local primitive equations under a composite restriction -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations SemanticChanges
open PolynomialCandidatePointOverlap

section Composite

variable {X Y Z : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    (i : Interpretation S T) (H : SheafPolynomialCarrierMaps i A B)

/-- When the actual pulled module maps preserve the operations, their
composite restriction preserves them in the canonical composite models. -/
theorem originalPreserves_pullback_comp (f : Y ⟶ X) (g : Z ⟶ Y)
    (preserves : SheafPolynomialPreserves i (A.pullback f) (B.pullback f)
      (fun s => (Scheme.Modules.pullback f).map (H s))) :
    SheafPolynomialPreserves i (A.pullback (g ≫ f)) (B.pullback (g ≫ f))
      (fun s => (Scheme.Modules.pullback (g ≫ f)).map (H s)) := by
  let J : SheafPolynomialChange i (A.pullback f) (B.pullback f) :=
    ⟨fun s => (Scheme.Modules.pullback f).map (H s), preserves⟩
  let K := (J.pullback g).conjugateByModelIso (A.pullbackCompIso f g).symm (B.pullbackCompIso f g).symm
  have maps : K.onSort = fun s => (Scheme.Modules.pullback (g ≫ f)).map (H s) := by
    funext s
    let a := (Scheme.Modules.pullbackComp g f).app (A.str.carrier s)
    let b := (Scheme.Modules.pullbackComp g f).app (B.str.carrier (i.onSort s))
    change a.inv ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (H s)) ≫ b.hom =
      (Scheme.Modules.pullback (g ≫ f)).map (H s)
    apply (cancel_epi a.hom).1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      (Scheme.Modules.pullbackComp g f).hom.naturality (H s)
  exact maps ▸ K.preserves

end Composite

/-- Pulling a raw rectangular map to the two canonical frames applies the
scheme's section map to its individual entries. -/
theorem originalFramedMatrix_pullback {X Y : Scheme.{u}} {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → X.Modules) (F : tau.SortType → X.Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ E s)
    (b : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ F t)
    (f : Y ⟶ X) (s : sig.SortType) (t : tau.SortType) (H : E s ⟶ F t) :
    freeChartLinearMapMatrixEquiv (canonicalPulledFrame m E a f s) (canonicalPulledFrame n F b f t)
      ((Scheme.Modules.pullback f).map H) =
      (freeChartLinearMapMatrixEquiv (a s) (b t) H).map f.appTop.hom := by
  rw [freeChartLinearMapMatrixEquiv_apply, freeChartLinearMapMatrixEquiv_apply,
    framedPullbackMap m n E F a b f s t H]
  ext x y
  rw [Matrix.map_apply, freeSheafLinearMapMatrix_globalBasis, freeSheafLinearMapMatrix_globalBasis]
  exact RealizationFamilies.Quotient.freeSheafMapPullback_globalBasis f (m s) (n t)
    ((a s).hom ≫ H ≫ (b t).inv) x y

end SHIGURE.ConstrainedChanges
