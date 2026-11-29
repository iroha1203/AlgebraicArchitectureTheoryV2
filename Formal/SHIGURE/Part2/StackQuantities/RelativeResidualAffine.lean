import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeometry
import Formal.SHIGURE.Part2.StackQuantities.SymmetricLocalization

/-! # Affine residual sources for the written quantity types

Implementation notes: the coordinate comparison below is built from the
actual scalar extension of every written relation quotient and the small
direct sum. It is then compared with the original `quantityBaseChangeMap`.
Thus the tensor source of the old Law ideal and the image ideal of the new
written Laws are kept distinct; no freeness or finite index restriction is
introduced.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualGeometry

open scoped TensorProduct Classical
open TensorProduct

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S J : Type u} {σ : PrimitiveLinearSignature S J}
  {τ : PrimitiveSetSignature J} {C : AffineCarriers R S J}
  (ops : PrimitiveLinearInterpretation C σ) (Q : QuantitySignature k S J σ)
  (A : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]

/-- Theorem 6.10's affine quantity module comparison is the tensor/direct-sum
comparison followed by each original written cokernel comparison. -/
def quantityModuleBaseChangeEquiv :
    (A ⊗[R] quantityModule ops Q) ≃ₗ[A] quantityModule (ops.baseChange A) Q :=
  (TensorProduct.directSumRight' R A A (fun q => (Q.type q).module C ops)).trans
    (DFinsupp.mapRange.linearEquiv (fun q =>
      ((Q.type q).baseChangeIso C ops A).toLinearEquiv))

/-- The quantity comparison retains each original summand and its actual
relation quotient, including infinitely many quantity sorts. -/
theorem quantityModuleBaseChangeEquiv_tmul_single (a : A) (q : Q.Quantity)
    (x : (Q.type q).module C ops) :
    quantityModuleBaseChangeEquiv ops Q A (a ⊗ₜ[R] DFinsupp.single q x) =
      DFinsupp.single q (((Q.type q).baseChangeIso C ops A).hom (a ⊗ₜ[R] x)) := by
  rw [quantityModuleBaseChangeEquiv, LinearEquiv.trans_apply]
  change (DFinsupp.mapRange.linearEquiv (fun q =>
      ((Q.type q).baseChangeIso C ops A).toLinearEquiv))
    (TensorProduct.directSumRight R A (fun q => (Q.type q).module C ops)
      (a ⊗ₜ[R] DirectSum.lof R Q.Quantity (fun q => (Q.type q).module C ops) q x)) = _
  rw [TensorProduct.directSumRight_tmul_lof]
  change DFinsupp.mapRange (fun q => ((Q.type q).baseChangeIso C ops A).toLinearEquiv)
    (fun q => map_zero _) (DFinsupp.single q (a ⊗ₜ[R] x)) = _
  rw [DFinsupp.mapRange_single]
  rfl

/-- The affine symmetric-algebra comparison is built from Lemma B.3 and
the actual tensor comparison of the original quantity module. -/
def quantityAlgebraBaseChangeEquiv :
    (A ⊗[R] SymmetricAlgebra R (quantityModule ops Q)) ≃ₐ[A]
      SymmetricAlgebra A (quantityModule (ops.baseChange A) Q) :=
  (SHIGURE.baseChangeSymmetric A (quantityModule ops Q)).trans
    (SHIGURE.symmetricMapEquiv (quantityModuleBaseChangeEquiv ops Q A))

/-- The affine algebra comparison on a tensor generator uses the quantity
comparison itself; no independent residual comparison is supplied. -/
theorem quantityAlgebraBaseChangeEquiv_tmul_ι (a : A) (x : quantityModule ops Q) :
    quantityAlgebraBaseChangeEquiv ops Q A (a ⊗ₜ[R] SymmetricAlgebra.ι R _ x) =
      SymmetricAlgebra.ι A _ (quantityModuleBaseChangeEquiv ops Q A (a ⊗ₜ[R] x)) := by
  rw [quantityAlgebraBaseChangeEquiv, AlgEquiv.trans_apply,
    SHIGURE.baseChangeSymmetric_tmul_ι, SHIGURE.symmetricMapEquiv_ι]

/-- The original scalar coordinate map sends a quantity generator through
the constructed tensor comparison of its whole small module family. -/
theorem quantityBaseChangeMap_ι (x : quantityModule ops Q) :
    quantityBaseChangeMap ops Q A (SymmetricAlgebra.ι R _ x) =
      SymmetricAlgebra.ι A _ (quantityModuleBaseChangeEquiv ops Q A (1 ⊗ₜ[R] x)) := by
  classical
  let N := quantityModule (ops.baseChange A) Q
  let T := SymmetricAlgebra A N
  letI : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change (SymmetricAlgebra.lift _) (SymmetricAlgebra.ι R (quantityModule ops Q) x) = _
  rw [SymmetricAlgebra.lift_ι_apply]
  induction x using DFinsupp.induction with
  | h0 => simp only [map_zero, tmul_zero]
  | ha q y z hq hy hz =>
      rw [map_add, tmul_add, map_add, map_add, hz]
      congr 1
      change (DFinsupp.lsum R _)
        (DFinsupp.single (β := fun i => (Q.type i).module C ops) q y) = _
      rw [DFinsupp.lsum_single, quantityModuleBaseChangeEquiv_tmul_single]
      rfl

/-- The original written scalar coordinate map retains the original
coefficient map. This API exposes the scalar calculation for its ring map. -/
theorem quantityBaseChangeMap_scalar (r : R) :
    quantityBaseChangeMap ops Q A
      (algebraMap R (SymmetricAlgebra R (quantityModule ops Q)) r) =
        algebraMap A (SymmetricAlgebra A (quantityModule (ops.baseChange A) Q))
          (algebraMap R A r) := by
  classical
  let N := quantityModule (ops.baseChange A) Q
  let T := SymmetricAlgebra A N
  letI : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change (SymmetricAlgebra.lift _) (algebraMap R _ r) = algebraMap R T r
  exact (SymmetricAlgebra.lift _).commutes r

/-- The constructed tensor algebra isomorphism restricts to the coordinate
map used by the original all-coefficient residual theorem. -/
theorem quantityAlgebraBaseChangeEquiv_coordinateMap :
    (quantityAlgebraBaseChangeEquiv ops Q A).toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        SymmetricAlgebra R (quantityModule ops Q) →ₐ[R]
          A ⊗[R] SymmetricAlgebra R (quantityModule ops Q)).toRingHom =
      quantityBaseChangeMap ops Q A := by
  apply RingHom.ext
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
      rw [RingHom.comp_apply]
      change quantityAlgebraBaseChangeEquiv ops Q A
        ((1 : A) ⊗ₜ[R] algebraMap R (SymmetricAlgebra R (quantityModule ops Q)) r) = _
      rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply R A,
        AlgEquiv.commutes, quantityBaseChangeMap_scalar]
  | ι m =>
      change quantityAlgebraBaseChangeEquiv ops Q A (1 ⊗ₜ[R] SymmetricAlgebra.ι R _ m) = _
      rw [quantityAlgebraBaseChangeEquiv_tmul_ι, quantityBaseChangeMap_ι]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra k R] [Algebra k A] [IsScalarTower k R A] in
/-- A spanning family stays spanning after the actual scalar-extension
comparison of a written input type. This uses the old family, rather than
freely re-enumerating all new module elements. -/
theorem inputGenerators_baseChange_spans {V : LawInputs S J} (G : InputGenerators C V)
    (spans : G.Spans) : (G.baseChange A).Spans := by
  intro i
  have hspan : Submodule.span A (Set.range (fun x => (1 : A) ⊗ₜ[R] G.vector i x)) = ⊤ := by
    have h := congrArg (fun p : Submodule R ((V.moduleType i).interpret C) => p.baseChange A)
      (spans i)
    simpa only [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] using h
  let e := ((V.moduleType i).baseChangeIso C A).toLinearEquiv
  change Submodule.span A (Set.range (fun x => e (1 ⊗ₜ[R] G.vector i x))) = ⊤
  rw [show Set.range (fun x => e (1 ⊗ₜ[R] G.vector i x)) =
    e '' Set.range (fun x => (1 : A) ⊗ₜ[R] G.vector i x) from Set.range_comp _ _]
  change Submodule.span A (e.toLinearMap '' _) = ⊤
  rw [← Submodule.map_span, hspan, Submodule.map_top]
  exact LinearEquiv.range e

variable (setOps : PrimitiveSetInterpretation C τ)
  (L : QuantityLawPresentation C τ Q)
  (G : ∀ l, InputGenerators C (L.inputs l))

/-- The image ideal transported through the actual affine comparison is
exactly the all-coefficient ideal of the scalar-extended written Laws. -/
theorem writtenResidualImage_baseChange (spans : ∀ l, (G l).Spans) :
    (SHIGURE.baseChangeIdeal (R := R) A (residualIdeal ops setOps Q L G)).map
      (quantityAlgebraBaseChangeEquiv ops Q A).toRingHom =
        residualIdeal (ops.baseChange A) (setOps.baseChange A) Q (L.baseChange Q A)
          (fun l => (G l).baseChange A) := by
  change ((residualIdeal ops setOps Q L G).map
    (Algebra.TensorProduct.includeRight : SymmetricAlgebra R (quantityModule ops Q) →ₐ[R]
      A ⊗[R] SymmetricAlgebra R (quantityModule ops Q)).toRingHom).map
        (quantityAlgebraBaseChangeEquiv ops Q A).toRingHom = _
  rw [Ideal.map_map,
    quantityAlgebraBaseChangeEquiv_coordinateMap]
  exact residualIdeal_baseChange ops setOps Q L G spans A

/-- The residual source after an affine test is the tensor of the original
all-coefficient Law ideal. Only its target is changed to the new coordinates. -/
def writtenResidualInclusion :
    A ⊗[R] (residualIdeal ops setOps Q L G) →ₗ[A]
      SymmetricAlgebra A (quantityModule (ops.baseChange A) Q) :=
  comparedResidualInclusion A (residualIdeal ops setOps Q L G)
    (quantityAlgebraBaseChangeEquiv ops Q A)

/-- The actual range of the original pulled-back residual morphism is the
ideal of the scalar-extended written Laws, including for nonflat tests. -/
theorem writtenResidualInclusion_range (spans : ∀ l, (G l).Spans) :
    (writtenResidualInclusion ops Q A setOps L G).range =
      (residualIdeal (ops.baseChange A) (setOps.baseChange A) Q (L.baseChange Q A)
        (fun l => (G l).baseChange A)).restrictScalars A := by
  rw [writtenResidualInclusion, comparedResidualInclusion_range,
    writtenResidualImage_baseChange ops Q A setOps L G spans]

/-- Theorem 6.10's affine quotient comparison is obtained by quotienting by
the actual image; the tensor source remains the domain of its separate map. -/
def writtenResidualQuotientBaseChangeEquiv (spans : ∀ l, (G l).Spans) :
    (A ⊗[R] quantityLawAlgebra ops setOps Q L G) ≃ₐ[A]
      quantityLawAlgebra (ops.baseChange A) (setOps.baseChange A) Q (L.baseChange Q A)
        (fun l => (G l).baseChange A) :=
  (comparedResidualQuotientEquiv A (residualIdeal ops setOps Q L G)
    (quantityAlgebraBaseChangeEquiv ops Q A)).trans
      (Ideal.quotientEquivAlgOfEq A (writtenResidualImage_baseChange ops Q A setOps L G spans))

/-- Independent universal semantics for the extended written Laws are
equivalent to killing the actual pulled-back source map. No residual
certificate is an input to this equivalence. -/
theorem extendedLawsHold_iff_kills_source
    (spans : ∀ l, (G l).Spans)
    (q : QuantityCandidate (ops.baseChange A) Q A) :
    (L.baseChange Q A).UniversallyHolds (ops.baseChange A) (setOps.baseChange A) Q q ↔
      (SymmetricAlgebra.lift q).toLinearMap.comp
        (writtenResidualInclusion ops Q A setOps L G) = 0 := by
  rw [universallyHolds_iff_residualIdeal_le_ker (ops.baseChange A) (setOps.baseChange A) Q
    (L.baseChange Q A) (fun l => (G l).baseChange A)
      (fun l => inputGenerators_baseChange_spans (A := A) (G l) (spans l)) q]
  constructor
  · intro kills
    ext y
    apply kills
    exact (writtenResidualInclusion_range ops Q A setOps L G spans).le ⟨_, rfl⟩
  · intro kills x hx
    have hx' : x ∈ (writtenResidualInclusion ops Q A setOps L G).range := by
      rw [writtenResidualInclusion_range ops Q A setOps L G spans]
      exact hx
    obtain ⟨y, rfl⟩ := hx'
    exact congrArg (fun f => f y) kills

end SHIGURE.StackQuantities.ResidualGeometry
