import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ModuleSheafTopSections
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Rectangular matrices of actual finite free sheaf maps

The linear part of Chapter 7's polynomial changes uses arbitrary maps between
the named free module sheaves. Its matrices have target rows and source columns,
including zero ranks, over the actual global section ring of any scheme.

Implementation notes: the classification is the native free-sheaf universal
property followed by the existing top-section and named-coordinate equivalences.
We retain `ULift (Fin n)` only at the existing sheaf interface. Restricting to
automorphisms would lose rectangular and noninvertible linear changes.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite
open scoped Matrix

/-- Chapter 7's arbitrary linear changes are actual free-sheaf morphisms with
rectangular global coefficient matrices. Only the scheme and the two ranks
are input; neither invertibility nor a nonzero coefficient ring is assumed. -/
def freeSheafLinearMapMatrixEquiv (X : Scheme.{u}) (m n : ℕ) :
    ((SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))) ≃
      Matrix (Fin n) (Fin m) Γ(X, ⊤) :=
  (SheafOfModules.freeHomEquiv (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))).trans
    ((Equiv.piCongrRight fun _ => moduleSectionsTopEquiv (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))).trans
      ((Equiv.piCongrLeft (fun _ => (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))).val.obj (op ⊤))
        Equiv.ulift).trans
        ((Equiv.piCongrRight fun _ =>
          (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).toEquiv).trans
          (Equiv.piComm fun (_ : Fin m) (_ : Fin n) => Γ(X, ⊤)))))

/-- Proposition 7.9(3) free chart rule. The matrix equivalence reconstructs the sheaf morphism from
its global entries for independently chosen ranks. -/
theorem freeSheafLinearMapMatrix_left_inv (X : Scheme.{u}) (m n : ℕ)
    (f : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))) :
    (freeSheafLinearMapMatrixEquiv X m n).symm
      (freeSheafLinearMapMatrixEquiv X m n f) = f :=
  (freeSheafLinearMapMatrixEquiv X m n).symm_apply_apply f

/-- Proposition 7.9(3) coordinate rule. Reading the map built from a rectangular array recovers
every entry, including the cases of zero rank. -/
theorem freeSheafLinearMapMatrix_right_inv (X : Scheme.{u}) (m n : ℕ)
    (A : Matrix (Fin n) (Fin m) Γ(X, ⊤)) :
    freeSheafLinearMapMatrixEquiv X m n
      ((freeSheafLinearMapMatrixEquiv X m n).symm A) = A :=
  (freeSheafLinearMapMatrixEquiv X m n).apply_symm_apply A

/-- API connecting the classification to the native named generator. Each
entry evaluates the original sheaf map on that generator and reads its row. -/
theorem freeSheafLinearMapMatrix_namedGenerator (X : Scheme.{u}) (m n : ℕ)
    (f : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))))
    (i : Fin n) (j : Fin m) :
    freeSheafLinearMapMatrixEquiv X m n f i j =
      SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
        (f.val.app (op ⊤)
          ((SheafOfModules.ιFree (R := X.ringCatSheaf)
            (⟨j⟩ : ULift.{u} (Fin m))).val.app (op ⊤) (1 : Γ(X, ⊤)))) i := rfl

/-- API connecting the same entry to the standard coordinate vector through
the existing section equivalence; no new free sheaf representation is used. -/
theorem freeSheafLinearMapMatrix_globalBasis (X : Scheme.{u}) (m n : ℕ)
    (f : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))))
    (i : Fin n) (j : Fin m) :
    freeSheafLinearMapMatrixEquiv X m n f i j =
      SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
        (f.val.app (op ⊤)
          ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m).symm (Pi.single j 1))) i := by
  have h : (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m).symm (Pi.single j 1) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf)
        (⟨j⟩ : ULift.{u} (Fin m))).val.app (op ⊤) (1 : Γ(X, ⊤)) := by
    apply (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (SchemeDescent.freeModuleSheafSectionsEquiv_ιFree X ⊤ m j 1).symm
  rw [h]
  exact freeSheafLinearMapMatrix_namedGenerator X m n f i j

/-- Internal coordinate linear map for the actual top-open sheaf map.
Implementation notes: this is only conjugation by the existing named-section
equivalences; the public carrier remains the original sheaf morphism. -/
private def freeSheafCoordinateLinearMap (X : Scheme.{u}) (m n : ℕ)
    (f : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))) :
    (Fin m → Γ(X, ⊤)) →ₗ[Γ(X, ⊤)] (Fin n → Γ(X, ⊤)) :=
  (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).toLinearMap.comp
    ((f.val.app (op ⊤)).hom.comp
      (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m).symm.toLinearMap)

/-- Internal comparison with mathlib's rectangular matrix representation; this
allows its matrix composition theorem to apply to actual sheaf maps. -/
private theorem freeSheafLinearMapMatrix_eq_toMatrix (X : Scheme.{u}) (m n : ℕ)
    (f : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))) :
    freeSheafLinearMapMatrixEquiv X m n f =
      LinearMap.toMatrix' (freeSheafCoordinateLinearMap X m n f) := by
  ext i j
  exact freeSheafLinearMapMatrix_globalBasis X m n f i j

/-- Proposition 7.9(3) section formula. In free coordinates a global input vector tests the
classified sheaf map by ordinary matrix multiplication. -/
theorem freeSheafLinearMapMatrix_section (X : Scheme.{u}) (m n : ℕ)
    (f : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))))
    (x : Fin m → Γ(X, ⊤)) :
    SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
      (f.val.app (op ⊤) ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m).symm x)) =
      freeSheafLinearMapMatrixEquiv X m n f *ᵥ x := by
  rw [freeSheafLinearMapMatrix_eq_toMatrix]
  exact (LinearMap.toMatrix'_mulVec (freeSheafCoordinateLinearMap X m n f) x).symm

/-- API fixing the identity convention: the actual sheaf identity has the
identity matrix, on arbitrary schemes and also in rank zero. -/
theorem freeSheafLinearMapMatrix_id (X : Scheme.{u}) (n : ℕ) :
    freeSheafLinearMapMatrixEquiv X n n (𝟙 (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))) = 1 := by
  rw [freeSheafLinearMapMatrix_eq_toMatrix]
  have h : freeSheafCoordinateLinearMap X n n (𝟙 (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))) =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext i
    change SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
      ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm x) i = x i
    rw [LinearEquiv.apply_symm_apply]
  rw [h, LinearMap.toMatrix'_id]

/-- API fixing composition order: applying `f` and then `g` multiplies the
target matrix on the left, for arbitrary three ranks and actual sheaf maps. -/
theorem freeSheafLinearMapMatrix_comp (X : Scheme.{u}) (l m n : ℕ)
    (f : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin l))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))))
    (g : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m))) ⟶
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)))) :
    freeSheafLinearMapMatrixEquiv X l n (f ≫ g) =
      freeSheafLinearMapMatrixEquiv X m n g * freeSheafLinearMapMatrixEquiv X l m f := by
  rw [freeSheafLinearMapMatrix_eq_toMatrix, freeSheafLinearMapMatrix_eq_toMatrix,
    freeSheafLinearMapMatrix_eq_toMatrix, ← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro x
  funext i
  change SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
    (g.val.app (op ⊤) (f.val.app (op ⊤)
      ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ l).symm x))) i =
    SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
      (g.val.app (op ⊤) ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m).symm
        (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ m
          (f.val.app (op ⊤) ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ l).symm x))))) i
  rw [LinearEquiv.symm_apply_apply]

end SHIGURE.PolynomialRealizations
