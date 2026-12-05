import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisFamilies

/-! # Independent natural linear isomorphisms and extracted bases

Implementation notes: the two natural families are supplied before any matrix
is chosen. Their inverse equations define an isomorphism of the native free
carriers. Matrix extraction then constructs units; invertibility is proved
from those equations, without a determinant or nonzero-rank hypothesis.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {σ : Type u} {m : σ → ℕ}

/-- Independent all-algebra linear maps with both actual inverse equations. -/
structure NaturalLinearStateIso (R : Type u) [CommRing R] {σ : Type u} (m : σ → ℕ) where
  hom : NaturalLinearStateFamily R id m m
  inv : NaturalLinearStateFamily R id m m
  hom_inv_id : inv.comp hom = identityLinearStateFamily R m
  inv_hom_id : hom.comp inv = identityLinearStateFamily R m

namespace NaturalLinearStateIso

/-- The independent forward and inverse families determine the isomorphism. -/
@[ext] theorem ext {a b : NaturalLinearStateIso R m}
    (hh : a.hom = b.hom) (hi : a.inv = b.inv) : a = b := by
  cases a
  cases b
  cases hh
  cases hi
  rfl

/-- The inverse family undoes the forward map on every coefficient algebra. -/
@[simp] theorem inv_hom_apply (a : NaturalLinearStateIso R m)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S) :
    a.inv.app S s (a.hom.app S s x) = x :=
  congrArg (fun H : NaturalLinearStateFamily R id m m => H.app S s x) a.hom_inv_id

/-- The forward family undoes the independent inverse on every coefficient algebra. -/
@[simp] theorem hom_inv_apply (a : NaturalLinearStateIso R m)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) (x : Fin (m s) → S) :
    a.hom.app S s (a.inv.app S s x) = x :=
  congrArg (fun H : NaturalLinearStateFamily R id m m => H.app S s x) a.inv_hom_id

/-- Read an independently given natural isomorphism as the actual native linear equivalence. -/
def carrierEquiv (a : NaturalLinearStateIso R m)
    (S : Type u) [CommRing S] [Algebra R S] (s : σ) :
    (Fin (m s) → S) ≃ₗ[S] (Fin (m s) → S) where
  toFun := a.hom.app S s
  invFun := a.inv.app S s
  left_inv := a.inv_hom_apply S s
  right_inv := a.hom_inv_apply S s
  map_add' := a.hom.app_add S s
  map_smul' := a.hom.app_smul S s

/-- The extracted forward matrices have the extracted inverse matrices as inverses. -/
theorem hom_matrices_mul_inv (a : NaturalLinearStateIso R m) (s : σ) :
    (show Matrix (Fin (m s)) (Fin (m s)) R from a.hom.matrices s) *
      (show Matrix (Fin (m s)) (Fin (m s)) R from a.inv.matrices s) = 1 := by
  have h := congrArg (fun H : NaturalLinearStateFamily R id m m => H.matrices s)
    a.inv_hom_id
  simpa only [NaturalLinearStateFamily.matrices_comp, StateMatrices.comp,
    identityLinearStateFamily_matrices, StateMatrices.identity] using h

/-- The reverse matrix product is also the identity, including rank zero and zero rings. -/
theorem inv_matrices_mul_hom (a : NaturalLinearStateIso R m) (s : σ) :
    (show Matrix (Fin (m s)) (Fin (m s)) R from a.inv.matrices s) *
      (show Matrix (Fin (m s)) (Fin (m s)) R from a.hom.matrices s) = 1 := by
  have h := congrArg (fun H : NaturalLinearStateFamily R id m m => H.matrices s)
    a.hom_inv_id
  simpa only [NaturalLinearStateFamily.matrices_comp, StateMatrices.comp,
    identityLinearStateFamily_matrices, StateMatrices.identity] using h

/-- Extract actual GL elements from independent natural inverse families. -/
def toBasisFamily (a : NaturalLinearStateIso R m) : PolynomialBasisFamily R m :=
  fun s => ⟨a.hom.matrices s, a.inv.matrices s,
    a.hom_matrices_mul_inv s, a.inv_matrices_mul_hom s⟩

/-- Matrix extraction of the constructed units is exactly the original forward extraction. -/
@[simp] theorem toBasisFamily_matrices (a : NaturalLinearStateIso R m) :
    a.toBasisFamily.matrices = a.hom.matrices := rfl

/-- Extracting units and extending entries recovers the full independent forward family. -/
@[simp] theorem toBasisFamily_natural (a : NaturalLinearStateIso R m) :
    a.toBasisFamily.natural = a.hom := a.hom.toNatural_matrices

/-- The inverse units similarly recover the independent inverse family. -/
@[simp] theorem toBasisFamily_inv_natural (a : NaturalLinearStateIso R m) :
    a.toBasisFamily⁻¹.natural = a.inv := a.inv.toNatural_matrices

/-- Identity is supplied on all coefficient algebras, rather than reconstructed from a matrix. -/
def refl : NaturalLinearStateIso R m where
  hom := identityLinearStateFamily R m
  inv := identityLinearStateFamily R m
  hom_inv_id := NaturalLinearStateFamily.comp_identity _
  inv_hom_id := NaturalLinearStateFamily.comp_identity _

/-- Reverse an independently supplied natural isomorphism. -/
def symm (a : NaturalLinearStateIso R m) : NaturalLinearStateIso R m where
  hom := a.inv
  inv := a.hom
  hom_inv_id := a.inv_hom_id
  inv_hom_id := a.hom_inv_id

end NaturalLinearStateIso

namespace PolynomialBasisFamily

/-- Every basis family gives independent natural forward and inverse maps on all algebras. -/
def toNaturalIso (G : PolynomialBasisFamily R m) : NaturalLinearStateIso R m where
  hom := G.natural
  inv := G⁻¹.natural
  hom_inv_id := by rw [← natural_mul, inv_mul_cancel, natural_one]
  inv_hom_id := by rw [← natural_mul, mul_inv_cancel, natural_one]

/-- Extracting the units from their actual natural maps recovers each chosen GL component. -/
@[simp] theorem toNaturalIso_toBasisFamily (G : PolynomialBasisFamily R m) :
    G.toNaturalIso.toBasisFamily = G := by
  funext s
  apply Units.ext
  exact congrFun G.natural_matrices s

end PolynomialBasisFamily

namespace NaturalLinearStateIso

/-- Both independent families survive extraction and reconstruction. -/
@[simp] theorem toBasisFamily_toNaturalIso (a : NaturalLinearStateIso R m) :
    a.toBasisFamily.toNaturalIso = a := by
  apply ext
  · exact a.toBasisFamily_natural
  · exact a.toBasisFamily_inv_natural

end NaturalLinearStateIso

/-- All independent natural linear isomorphisms correspond to all-sort GL families. -/
def naturalLinearStateIsoEquiv : NaturalLinearStateIso R m ≃ PolynomialBasisFamily R m where
  toFun := NaturalLinearStateIso.toBasisFamily
  invFun := PolynomialBasisFamily.toNaturalIso
  left_inv := NaturalLinearStateIso.toBasisFamily_toNaturalIso
  right_inv := PolynomialBasisFamily.toNaturalIso_toBasisFamily

end SHIGURE.PolynomialRealizations
