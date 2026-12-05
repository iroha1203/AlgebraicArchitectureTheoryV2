import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FreeSheafLinearMatrices
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearBasisIsomorphisms
import Formal.SHIGURE.Part2.Quotient.FreeFramePullback

/-! # Polynomial bases as actual free-module-sheaf automorphisms

Proposition 7.9(2)'s all-sort bases use the same native free-sheaf
representation as Part II. The equivalence below is sortwise, with no
primitive stabilizer. Its computations retain the actual global named
basis and actual pullback maps on arbitrary schemes, including rank zero.

Implementation notes: Part II already proves the free-sheaf matrix theorem
and its pullback naturality. We use these results directly rather than
constructing a second sheaf model or proving another matrix classification.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite
open RealizationFamilies RealizationFamilies.Quotient

variable {σ : Type u}

/-- Proposition 7.9(2)'s all-sort bases are all actual automorphisms of the
named finite free sheaves, with the original multiplication on both sides. -/
def polynomialBasisSheafAutomorphismMulEquiv (X : Scheme.{u}) (m : σ → ℕ) :
    PolynomialBasisFamily Γ(X, ⊤) m ≃*
      (∀ s, Aut (Marked.freeModuleSheaf X (m s))) where
  toFun G s := (freeSheafAutomorphismMulEquiv X (m s)).symm (G s)
  invFun a s := freeSheafAutomorphismMulEquiv X (m s) (a s)
  left_inv G := funext (fun s => (freeSheafAutomorphismMulEquiv X (m s)).apply_symm_apply (G s))
  right_inv a := funext (fun s => (freeSheafAutomorphismMulEquiv X (m s)).symm_apply_apply (a s))
  map_mul' G F := funext (fun s => (freeSheafAutomorphismMulEquiv X (m s)).symm.map_mul (G s) (F s))

/-- Every chosen basis is recovered as a whole family after native sheaf realization. -/
theorem polynomialBasisSheafAutomorphism_left_inv (X : Scheme.{u}) (m : σ → ℕ)
    (G : PolynomialBasisFamily Γ(X, ⊤) m) :
    (polynomialBasisSheafAutomorphismMulEquiv X m).symm
      (polynomialBasisSheafAutomorphismMulEquiv X m G) = G :=
  (polynomialBasisSheafAutomorphismMulEquiv X m).symm_apply_apply G

/-- Every independently supplied family of actual sheaf automorphisms is recovered whole. -/
theorem polynomialBasisSheafAutomorphism_right_inv (X : Scheme.{u}) (m : σ → ℕ)
    (a : ∀ s, Aut (Marked.freeModuleSheaf X (m s))) :
    polynomialBasisSheafAutomorphismMulEquiv X m
      ((polynomialBasisSheafAutomorphismMulEquiv X m).symm a) = a :=
  (polynomialBasisSheafAutomorphismMulEquiv X m).apply_symm_apply a

/-- The unit basis is the actual identity automorphism on every sort. -/
theorem polynomialBasisSheafAutomorphism_one (X : Scheme.{u}) (m : σ → ℕ) :
    polynomialBasisSheafAutomorphismMulEquiv X m 1 = 1 :=
  map_one _

/-- Multiplication of polynomial bases is multiplication of the entire native automorphism family. -/
theorem polynomialBasisSheafAutomorphism_mul (X : Scheme.{u}) (m : σ → ℕ)
    (G F : PolynomialBasisFamily Γ(X, ⊤) m) :
    polynomialBasisSheafAutomorphismMulEquiv X m (G * F) =
      polynomialBasisSheafAutomorphismMulEquiv X m G *
        polynomialBasisSheafAutomorphismMulEquiv X m F :=
  map_mul _ _ _

/-- The native sheaf map on every named global basis vector has exactly the
original chosen basis-matrix entry; this is the concrete Part II readout. -/
theorem polynomialBasisSheafAutomorphism_globalBasis (X : Scheme.{u}) (m : σ → ℕ)
    (G : PolynomialBasisFamily Γ(X, ⊤) m) (s : σ) (i j : Fin (m s)) :
    SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)
      ((polynomialBasisSheafAutomorphismMulEquiv X m G s).hom.val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)).symm (Pi.single j 1))) i =
      G s i j := by
  have h : freeSheafAutomorphismEquiv X (m s)
      (polynomialBasisSheafAutomorphismMulEquiv X m G s) = G s :=
    (freeSheafAutomorphismMulEquiv X (m s)).apply_symm_apply (G s)
  exact (freeSheafAutomorphismEquiv_apply X (m s)
    (polynomialBasisSheafAutomorphismMulEquiv X m G s) i j).symm.trans
      (congrArg (fun a : Matrix.GeneralLinearGroup (Fin (m s)) Γ(X, ⊤) => a i j) h)

/-- The same computation uses the native `ιFree` generator, without replacing
the sheaf map by a coordinate function. -/
theorem polynomialBasisSheafAutomorphism_namedGenerator (X : Scheme.{u}) (m : σ → ℕ)
    (G : PolynomialBasisFamily Γ(X, ⊤) m) (s : σ) (i j : Fin (m s)) :
    SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)
      ((polynomialBasisSheafAutomorphismMulEquiv X m G s).hom.val.app (op ⊤)
        ((SheafOfModules.ιFree (R := X.ringCatSheaf)
          (⟨j⟩ : ULift.{u} (Fin (m s)))).val.app (op ⊤) (1 : Γ(X, ⊤)))) i = G s i j := by
  have h : (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)).symm (Pi.single j 1) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf)
        (⟨j⟩ : ULift.{u} (Fin (m s)))).val.app (op ⊤) (1 : Γ(X, ⊤)) := by
    apply (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (SchemeDescent.freeModuleSheafSectionsEquiv_ιFree X ⊤ (m s) j 1).symm
  rw [← h]
  exact polynomialBasisSheafAutomorphism_globalBasis X m G s i j

/-- Inverse extraction reads the actual global basis images of each independently
given sheaf automorphism, retaining every matrix coordinate. -/
theorem polynomialBasisSheafAutomorphism_extract (X : Scheme.{u}) (m : σ → ℕ)
    (a : ∀ s, Aut (Marked.freeModuleSheaf X (m s))) (s : σ) (i j : Fin (m s)) :
    (polynomialBasisSheafAutomorphismMulEquiv X m).symm a s i j =
      SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)
        ((a s).hom.val.app (op ⊤)
          ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)).symm (Pi.single j 1))) i :=
  freeSheafAutomorphismEquiv_apply X (m s) (a s) i j

/-- Actual free-sheaf pullback is precisely entrywise coefficient transport of
all-sort bases, on arbitrary scheme morphisms. -/
theorem polynomialBasisSheafAutomorphism_pullback {X Y : Scheme.{u}}
    (f : Y ⟶ X) (m : σ → ℕ) (G : PolynomialBasisFamily Γ(X, ⊤) m) :
    polynomialBasisSheafAutomorphismMulEquiv Y m (PolynomialBasisFamily.mapRing f.appTop.hom G) =
      fun s => freeSheafAutomorphismPullback f (m s)
        (polynomialBasisSheafAutomorphismMulEquiv X m G s) := by
  funext s
  apply (freeSheafAutomorphismEquiv Y (m s)).injective
  have hY : freeSheafAutomorphismEquiv Y (m s)
      (polynomialBasisSheafAutomorphismMulEquiv Y m
        (PolynomialBasisFamily.mapRing f.appTop.hom G) s) =
      PolynomialBasisFamily.mapRing f.appTop.hom G s :=
    (freeSheafAutomorphismMulEquiv Y (m s)).apply_symm_apply _
  have hX : freeSheafAutomorphismEquiv X (m s)
      (polynomialBasisSheafAutomorphismMulEquiv X m G s) = G s :=
    (freeSheafAutomorphismMulEquiv X (m s)).apply_symm_apply _
  rw [hY, freeSheafAutomorphismEquiv_natural, hX]
  rfl

/-- The natural-family GL recovery and native sheaf recovery use the very same
forward matrix entries, rather than a second comparison matrix. -/
theorem NaturalLinearStateIso.sheafAutomorphism_globalBasis (X : Scheme.{u}) (m : σ → ℕ)
    (a : NaturalLinearStateIso Γ(X, ⊤) m) (s : σ) (i j : Fin (m s)) :
    SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)
      ((polynomialBasisSheafAutomorphismMulEquiv X m a.toBasisFamily s).hom.val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ (m s)).symm (Pi.single j 1))) i =
      a.hom.matrices s i j :=
  polynomialBasisSheafAutomorphism_globalBasis X m a.toBasisFamily s i j

/-- The rectangular classification extends Part II's existing GL equivalence:
on an actual automorphism it returns precisely its existing invertible matrix. -/
theorem freeSheafLinearMapMatrix_automorphism (X : Scheme.{u}) (n : ℕ)
    (a : Aut (Marked.freeModuleSheaf X n)) :
    freeSheafLinearMapMatrixEquiv X n n a.hom =
      (RealizationFamilies.Quotient.freeSheafAutomorphismEquiv X n a).val := by
  ext i j
  exact (freeSheafLinearMapMatrix_globalBasis X n n a.hom i j).trans
    (RealizationFamilies.Quotient.freeSheafAutomorphismEquiv_apply X n a i j).symm

end SHIGURE.PolynomialRealizations
