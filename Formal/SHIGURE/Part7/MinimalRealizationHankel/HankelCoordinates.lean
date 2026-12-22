import Formal.SHIGURE.Part2.MinimalScheme.AffineComparison
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Fixed input and output coordinates

Theorem 23.10 uses matrices of sections of maps between the two free
word modules. Corollary 20.17 reads the same coordinates on each
individual input and output port.

## Implementation notes

A scalar entry is a morphism of structure modules. Its value on an
open is obtained by acting on the unit section. The linear matrix uses
the actual section equivalences of the named generators from Part 2.
Only the ports are given fixed bases. The image of a Hankel map has
no chosen global basis.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent

noncomputable section

universe u

variable {X : Scheme.{u}} {m n : ℕ}

/-- The coordinate of a port map from the named input `i` to the named output `j`.
This is a map of copies of the structure sheaf before taking sections. -/
def portCoordinate (f : freeModule X m ⟶ freeModule X n) (i : Fin m) (j : Fin n) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨i⟩ : ULift.{u} (Fin m)) ≫ f ≫
    (freeSheafProductIso X n).hom ≫
      Pi.π (fun _ : ULift.{u} (Fin n) => SheafOfModules.unit X.ringCatSheaf) ⟨j⟩

/-- The section matrix with rows indexed by outputs and columns by inputs. -/
def portMatrix (f : freeModule X m ⟶ freeModule X n) (U : X.Opens) :
    Matrix (Fin n) (Fin m) Γ(X, U) :=
  LinearMap.toMatrix' <|
    (freeModuleSheafSectionsEquiv X U n).toLinearMap.comp <|
      (f.val.app (op U)).hom.comp (freeModuleSheafSectionsEquiv X U m).symm.toLinearMap

/-- A matrix entry is obtained by applying the named scalar coordinate
to the unit section. This comparison works on arbitrary opens. -/
theorem portMatrix_apply (f : freeModule X m ⟶ freeModule X n) (U : X.Opens)
    (i : Fin m) (j : Fin n) :
    portMatrix f U j i = (portCoordinate f i j).val.app (op U) (1 : Γ(X, U)) := by
  let e := freeModuleSheafSectionsEquiv X U m
  have h : e.symm (Pi.single i 1) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨i⟩ : ULift.{u} (Fin m))).val.app
        (op U) (1 : Γ(X, U)) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (freeModuleSheafSectionsEquiv_ιFree X U m i 1).symm
  change freeModuleSheafSectionsEquiv X U n
    (f.val.app (op U) (e.symm (Pi.single i 1))) j = _
  rw [h]
  rfl

/-- Restricting an entry of the matrix is the entry of the restricted map. -/
theorem portMatrix_restrict (f : freeModule X m ⟶ freeModule X n)
    {U V : X.Opens} (h : V ≤ U) :
    (portMatrix f U).map (X.presheaf.map (homOfLE h).op).hom = portMatrix f V := by
  ext j i
  rw [Matrix.map_apply, portMatrix_apply, portMatrix_apply]
  let g := portCoordinate f i j
  have he := congrArg (fun k => k (1 : Γ(X, U))) (g.val.naturality (homOfLE h).op).symm
  change X.presheaf.map (homOfLE h).op (g.val.app (op U) (1 : Γ(X, U))) =
    g.val.app (op V) (X.presheaf.map (homOfLE h).op (1 : Γ(X, U))) at he
  exact he.trans (congrArg (g.val.app (op V)) (map_one (X.presheaf.map (homOfLE h).op).hom))

/-- The coordinates on the whole test scheme determine the original sheaf map. -/
theorem portMatrix_ext {f g : freeModule X m ⟶ freeModule X n}
    (h : portMatrix f ⊤ = portMatrix g ⊤) : f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  have he : portMatrix f U = portMatrix g U := by
    rw [← portMatrix_restrict f (le_top : U ≤ ⊤), h, portMatrix_restrict]
  have hf := LinearMap.toMatrix'.injective he
  ext x
  let e := freeModuleSheafSectionsEquiv X U m
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  apply (freeModuleSheafSectionsEquiv X U n).injective
  exact LinearMap.congr_fun hf y

variable {P Q : X.Modules}

/-- Reading sections relative to a fixed free presentation of a port module. -/
def portSections (e : P ≅ freeModule X m) (U : X.Opens) :
    P.val.obj (op U) ≃ₗ[Γ(X, U)] (Fin m → Γ(X, U)) :=
  let F : X.Modules ⥤ ModuleCat Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
  (F.mapIso e).toLinearEquiv.trans
    (freeModuleSheafSectionsEquiv X U m)

/-- The matrix of a sheaf map in fixed port presentations. For the Hankel maps,
these are obtained by flattening the finite coproduct and product of ports. -/
def framedMatrix (e : P ≅ freeModule X m) (e' : Q ≅ freeModule X n)
    (f : P ⟶ Q) (U : X.Opens) : Matrix (Fin n) (Fin m) Γ(X, U) :=
  portMatrix (e.inv ≫ f ≫ e'.hom) U

/-- The matrix of a framed map acts by its actual map of sections, in the
chosen coordinates at each end. -/
theorem framedMatrix_toLin (e : P ≅ freeModule X m) (e' : Q ≅ freeModule X n)
    (f : P ⟶ Q) (U : X.Opens) :
    Matrix.toLin' (framedMatrix e e' f U) =
      (portSections e U).arrowCongr (portSections e' U) (f.val.app (op U)).hom := by
  rw [framedMatrix, portMatrix, Matrix.toLin'_toMatrix']
  rfl

/-- The same matrix equations can be read in any smaller neighbourhood. -/
theorem framedMatrix_restrict (e : P ≅ freeModule X m) (e' : Q ≅ freeModule X n)
    (f : P ⟶ Q) {U V : X.Opens} (h : V ≤ U) :
    (framedMatrix e e' f U).map (X.presheaf.map (homOfLE h).op).hom =
      framedMatrix e e' f V :=
  portMatrix_restrict _ h

end

end SHIGURE.MinimalScheme
