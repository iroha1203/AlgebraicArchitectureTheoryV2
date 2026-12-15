import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulCone
import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Data.List.Induction

/-!
# Tensoring the Koszul complex (Appendix C.3)

Implementation notes. The induction in Lemma C.3 adjoins the last element
by a cone. We keep the termwise equivalences in cone coordinates and check
the differential on pure tensors. Working directly with the categorical
differentials at each step would repeat the conversion from adjacent maps
to all pairs of indices. Tensor product extensionality makes this conversion
once, at the end, for the same tensor functor used to compute Tor.
-/

noncomputable section
namespace SHIGURE.Koszul
open CategoryTheory
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- Induction data for C.3 in the coordinates of the two chains. -/
private structure TensorComparison (K : Chain (ModuleCat.of R R)) (L : Chain M) where
  /-- The comparison in each homological degree. -/
  app : ∀ n, (K.X n ⊗[R] M) ≃ₗ[R] L.X n
  /-- The differential agrees on generators of the tensor product. -/
  comm : ∀ n (x : K.X (n+1)) (m : M),
    L.d n (app (n+1) (x ⊗ₜ[R] m)) = app n (K.d n x ⊗ₜ[R] m)

namespace TensorComparison

/-- For the empty sequence the degree-zero comparison is the left unitor. -/
private def startApp : ∀ n, ((Chain.start (ModuleCat.of R R)).X n ⊗[R] M) ≃ₗ[R]
    (Chain.start M).X n
  | 0 => TensorProduct.lid R M
  | _+1 => LinearEquiv.ofSubsingleton (PUnit.{u+1} ⊗[R] M) PUnit.{u+1}

/-- Both initial differentials vanish. -/
private def start : TensorComparison M (Chain.start (ModuleCat.of R R)) (Chain.start M) where
  app := startApp M
  comm := by
    intro n x m
    change 0 = startApp M n ((0 : (Chain.start (ModuleCat.of R R)).X n) ⊗ₜ[R] m)
    rw [TensorProduct.zero_tmul, map_zero]

variable {M} {K : Chain (ModuleCat.of R R)} {L : Chain M}
  (e : TensorComparison M K L)

/-- Tensor product distributes over the two summands in the cone of C.3. -/
private def coneApp : ∀ n, (K.coneX n ⊗[R] M) ≃ₗ[R] L.coneX n
  | 0 => e.app 0
  | n+1 => (TensorProduct.prodLeft R R (K.X (n+1)) (K.X n) M).trans
      ((e.app (n+1)).prodCongr (e.app n))

/-- The scalar term and the negative differential on the shifted summand
both commute with the comparison, so it passes to the next cone. -/
private def cone (r : R) : TensorComparison M (K.cone r) (L.cone r) where
  app := e.coneApp
  comm := by
    intro n z m
    cases n with
    | zero =>
      obtain ⟨x, y⟩ := z
      change L.d 0 (e.app 1 (x ⊗ₜ[R] m)) + r • e.app 0 (y ⊗ₜ[R] m) =
        e.app 0 ((K.d 0 x + r • y) ⊗ₜ[R] m)
      rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, e.comm]
    | succ n =>
      obtain ⟨x, y⟩ := z
      change (L.d (n+1) (e.app (n+2) (x ⊗ₜ[R] m)) + r • e.app (n+1) (y ⊗ₜ[R] m),
          -L.d n (e.app (n+1) (y ⊗ₜ[R] m))) =
        (e.app (n+1) ((K.d (n+1) x + r • y) ⊗ₜ[R] m), e.app n ((-K.d n y) ⊗ₜ[R] m))
      rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.neg_tmul,
        map_add, map_smul, map_neg, e.comm, e.comm]

/-- Extend the pure tensor calculation to the morphisms of the tensor complex. -/
private def iso :
    ((DerivedTensor.tensor M).mapHomologicalComplex (ComplexShape.down ℕ)).obj K.complex ≅
      L.complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (e.app n).toModuleIso) <| by
    intro i n h
    change n + 1 = i at h
    subst i
    rw [CategoryTheory.Functor.mapHomologicalComplex_obj_d, K.complex_d, L.complex_d]
    apply ModuleCat.hom_ext
    change (L.d n).comp (e.app (n+1)).toLinearMap =
      (e.app n).toLinearMap.comp ((K.d n).rTensor M)
    exact TensorProduct.ext' (e.comm n)

end TensorComparison

/-- Repeatedly adjoin the last scalar as in the proof of Lemma C.3. -/
private def tensorComparison (rs : List R) :
    TensorComparison M (koszul (ModuleCat.of R R) rs) (koszul M rs) := by
  induction rs using List.reverseRecOn with
  | nil => exact TensorComparison.start M
  | append_singleton rs r ih =>
    rw [koszul_append, koszul_append]
    exact ih.cone r

/-- Lemma C.3, comparison of the termwise tensor product with the Koszul
complex on the coefficients. This identification holds for every sequence. -/
def tensorIso (rs : List R) :
    ((DerivedTensor.tensor M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (koszul (ModuleCat.of R R) rs).complex ≅ (koszul M rs).complex :=
  (tensorComparison M rs).iso

end SHIGURE.Koszul
