import Formal.SHIGURE.Part2.StackQuantities.PrimitiveTypes

/-! # Scalar extension of primitive comparisons

The comparison is extended on the original carriers. Naturality is then proved
on the written type, before it is passed to its relation quotient.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open CategoryTheory
open scoped TensorProduct DirectSum Classical

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S J : Type u} {σ : PrimitiveLinearSignature S J}

/-- Arbitrary scalar extension of the original module and free-set comparisons. -/
def CarrierIso.baseChange {C C' : AffineCarriers R S J} (h : CarrierIso C C')
    (A : Type u) [CommRing A] [Algebra R A] :
    CarrierIso (C.baseChange A) (C'.baseChange A) where
  moduleIso s := LinearEquiv.baseChange R A _ _ (h.moduleIso s)
  setIso j := (TensorProduct.finsuppScalarRight R A A (C.setCarrier j)).symm.trans
    ((LinearEquiv.baseChange R A _ _ (h.setIso j)).trans
      (TensorProduct.finsuppScalarRight R A A (C'.setCarrier j)))

/-- The generator formula retains all coefficients of the original finite row. -/
theorem CarrierIso.baseChange_setIso_single {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (A : Type u) [CommRing A] [Algebra R A]
    (j : J) (x : C.setCarrier j) :
    (h.baseChange A).setIso j (Finsupp.single x 1) =
      Copying.mapRowCoefficients (algebraMap R A) (h.setIso j (Finsupp.single x 1)) := by
  change (Copying.copyBaseChangeLinear A (C'.setCarrier j))
    ((LinearEquiv.baseChange R A _ _ (h.setIso j))
      ((Copying.copyBaseChangeLinear A (C.setCarrier j)).symm (Finsupp.single x 1))) = _
  change (Copying.copyBaseChangeLinear A (C'.setCarrier j))
    ((LinearEquiv.baseChange R A _ _ (h.setIso j))
      ((Copying.copyBaseChangeLinear A (C.setCarrier j)).symm
        (Copying.stateBasis A (C.setCarrier j) x))) = _
  rw [← Copying.copyBaseChangeLinear_one_tmul_stateBasis (R := R) A x,
    LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul,
    Copying.copyBaseChangeLinear_one_tmul]
  rfl

/-- Copying equations survive every coefficient algebra, including the zero ring. -/
theorem CarrierIso.preservesCopying_baseChange {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (hp : h.PreservesCopying)
    (A : Type u) [CommRing A] [Algebra R A] : (h.baseChange A).PreservesCopying := by
  intro j x
  rw [h.baseChange_setIso_single A j x]
  exact Copying.isCopyRow_mapRowCoefficients _ (hp j x)

/-- The unit of coefficient extension on a written linear type. -/
def LinearInputType.extensionUnit (C : AffineCarriers R S J) (p : LinearInputType S J)
    (A : Type u) [CommRing A] [Algebra R A] (x : p.interpret C) :
    p.interpret (C.baseChange A) := (p.baseChangeIso C A).hom (1 ⊗ₜ[R] x)

/-- The extension unit preserves addition in the written input. -/
private theorem extensionUnit_add (C : AffineCarriers R S J) (p : LinearInputType S J)
    (A : Type u) [CommRing A] [Algebra R A] (x y : p.interpret C) :
    p.extensionUnit C A (x + y) = p.extensionUnit C A x + p.extensionUnit C A y := by
  simp [LinearInputType.extensionUnit, TensorProduct.tmul_add]

/-- The extension unit preserves a summand of the small direct sum. -/
private theorem extensionUnit_single (C : AffineCarriers R S J)
    (I : Type u) (p : I → LinearInputType S J)
    (A : Type u) [CommRing A] [Algebra R A] (i : I) (x : (p i).interpret C) :
    (LinearInputType.sum I p).extensionUnit C A (DFinsupp.single i x) =
      DFinsupp.single i ((p i).extensionUnit C A x) := by
  change (DFinsupp.mapRange.linearEquiv (fun i => ((p i).baseChangeIso C A).toLinearEquiv))
      (TensorProduct.directSumRight' R A A (fun i => (p i).interpret C)
        (1 ⊗ₜ[R] DFinsupp.single i x)) = _
  rw [TensorProduct.coe_directSumRight']
  change (DFinsupp.mapRange.linearEquiv (fun i => ((p i).baseChangeIso C A).toLinearEquiv))
      (TensorProduct.directSumRight R A (fun i => (p i).interpret C)
        (1 ⊗ₜ[R] DirectSum.lof R I (fun i => (p i).interpret C) i x)) = _
  rw [TensorProduct.directSumRight_tmul_lof]
  change DFinsupp.mapRange (fun i => ((p i).baseChangeIso C A).toLinearEquiv)
      (fun i => map_zero _) (DFinsupp.single i (1 ⊗ₜ[R] x)) = _
  rw [DFinsupp.mapRange_single]
  rfl

/-- The extension unit preserves the written pure tensor. -/
private theorem extensionUnit_tmul (C : AffineCarriers R S J) (p q : LinearInputType S J)
    (A : Type u) [CommRing A] [Algebra R A] (x : p.interpret C) (y : q.interpret C) :
    (LinearInputType.tensor p q).extensionUnit C A (x ⊗ₜ[R] y) =
      p.extensionUnit C A x ⊗ₜ[A] q.extensionUnit C A y := rfl

/-- The primitive comparison and scalar extension commute on every original input.
Small-sum indices remain arbitrary; tensor inputs are proved by pure tensors. -/
theorem CarrierIso.onType_extensionUnit {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (p : LinearInputType S J)
    (A : Type u) [CommRing A] [Algebra R A] (x : p.interpret C) :
    (h.baseChange A).onType p (p.extensionUnit C A x) =
      p.extensionUnit C' A (h.onType p x) := by
  induction p with
  | scalar => rfl
  | module s => rfl
  | freeSet j =>
      change (TensorProduct.finsuppScalarRight R A A (C'.setCarrier j))
        ((LinearEquiv.baseChange R A _ _ (h.setIso j))
          ((TensorProduct.finsuppScalarRight R A A (C.setCarrier j)).symm
            ((TensorProduct.finsuppScalarRight R A A (C.setCarrier j)) (1 ⊗ₜ[R] x)))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
  | sum I p ih =>
      induction x using DFinsupp.induction with
      | h0 => simp [LinearInputType.extensionUnit]
      | ha i y z hi hy hz =>
          rw [extensionUnit_add, map_add, map_add, extensionUnit_add, hz]
          congr 1
          rw [extensionUnit_single]
          change DFinsupp.mapRange (fun i => (h.baseChange A).onType (p i))
              (fun i => map_zero _) (DFinsupp.single i ((p i).extensionUnit C A y)) =
            (LinearInputType.sum I p).extensionUnit C' A
              (DFinsupp.mapRange (fun i => h.onType (p i)) (fun i => map_zero _)
                (DFinsupp.single i y))
          rw [DFinsupp.mapRange_single, DFinsupp.mapRange_single,
            extensionUnit_single, ih i]
  | tensor p q hp hq =>
      induction x using TensorProduct.induction_on with
      | zero => simp [LinearInputType.extensionUnit]
      | tmul x y =>
          rw [extensionUnit_tmul]
          change ((h.baseChange A).onType p (p.extensionUnit C A x)) ⊗ₜ[A]
            ((h.baseChange A).onType q (q.extensionUnit C A y)) =
            (LinearInputType.tensor p q).extensionUnit C' A
              ((h.onType p x) ⊗ₜ[R] (h.onType q y))
          rw [extensionUnit_tmul, hp, hq]
      | add x y hx hy =>
          rw [extensionUnit_add, map_add, hx, hy, map_add, extensionUnit_add]

/-- The full naturality square, with its value on every pure tensor. -/
theorem CarrierIso.onType_baseChange_tmul {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (p : LinearInputType S J)
    (A : Type u) [CommRing A] [Algebra R A] (a : A) (x : p.interpret C) :
    (h.baseChange A).onType p ((p.baseChangeIso C A).hom (a ⊗ₜ[R] x)) =
      (p.baseChangeIso C' A).hom (a ⊗ₜ[R] h.onType p x) := by
  have hs (y : p.interpret C) : a ⊗ₜ[R] y = a • (1 ⊗ₜ[R] y) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hs' (y : p.interpret C') : a ⊗ₜ[R] y = a • (1 ⊗ₜ[R] y) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, hs', map_smul, map_smul, map_smul]
  exact congrArg (a • ·) (h.onType_extensionUnit p A x)

/-- The naturality square is an equality of the actual linear maps. -/
theorem CarrierIso.onType_baseChange_naturality {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (p : LinearInputType S J)
    (A : Type u) [CommRing A] [Algebra R A] :
    ((h.baseChange A).onType p).toLinearMap.comp (p.baseChangeIso C A).hom.hom =
      (p.baseChangeIso C' A).hom.hom.comp ((h.onType p).toLinearMap.baseChange A) := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => exact h.onType_baseChange_tmul p A a x
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Units of scalar extension generate the entire interpreted type. -/
theorem LinearInputType.extensionUnit_ext (C : AffineCarriers R S J)
    (p : LinearInputType S J) (A : Type u) [CommRing A] [Algebra R A]
    {N : Type u} [AddCommGroup N] [Module A N]
    {f g : p.interpret (C.baseChange A) →ₗ[A] N}
    (hf : ∀ x, f (p.extensionUnit C A x) = g (p.extensionUnit C A x)) : f = g := by
  ext z
  obtain ⟨z, rfl⟩ := (p.baseChangeIso C A).toLinearEquiv.surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
      have hs : a ⊗ₜ[R] x = a • (1 ⊗ₜ[R] x) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, map_smul]
      exact congrArg (a • ·) (hf x)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Primitive maps respect the coefficient extension unit by their construction. -/
theorem PrimitiveLinearInterpretation.baseChange_map_extensionUnit
    {C : AffineCarriers R S J} (ops : PrimitiveLinearInterpretation C σ)
    (A : Type u) [CommRing A] [Algebra R A] (o : σ.Symbol)
    (x : (σ.source o).interpret C) :
    (ops.baseChange A).map o ((σ.source o).extensionUnit C A x) =
      (σ.target o).extensionUnit C A (ops.map o x) := by
  change (LinearInputType.baseChangeIso C (σ.target o) A).hom
    ((ops.map o).baseChange A
      ((LinearInputType.baseChangeIso C (σ.source o) A).inv
        ((LinearInputType.baseChangeIso C (σ.source o) A).hom (1 ⊗ₜ[R] x)))) = _
  rw [Iso.hom_inv_id_apply]
  rfl

/-- Preservation of original primitive operations survives arbitrary scalar extension. -/
theorem CarrierIso.preserves_baseChange {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (A : Type u) [CommRing A] [Algebra R A] :
    (h.baseChange A).Preserves (ops.baseChange A) (ops'.baseChange A) := by
  intro o
  apply (σ.source o).extensionUnit_ext C A
  intro x
  change (h.baseChange A).onType (σ.target o)
      ((ops.baseChange A).map o ((σ.source o).extensionUnit C A x)) =
    (ops'.baseChange A).map o
      ((h.baseChange A).onType (σ.source o) ((σ.source o).extensionUnit C A x))
  rw [ops.baseChange_map_extensionUnit, h.onType_extensionUnit,
    h.onType_extensionUnit, ops'.baseChange_map_extensionUnit]
  exact congrArg ((σ.target o).extensionUnit C' A)
    (congrArg (fun f => f x) (hp o))

/-- Quotient comparisons act on the original generator representatives. -/
theorem QuantityType.comparisonIso_mkQ (p : QuantityType k S J σ)
    {C C' : AffineCarriers R S J} (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ) (ops' : PrimitiveLinearInterpretation C' σ)
    (hp : h.Preserves ops ops') (x : p.generators.interpret C) :
    p.comparisonIso h ops ops' hp ((p.differential.eval ops).range.mkQ x) =
      (p.differential.eval ops').range.mkQ (h.onType p.generators x) := rfl

/-- Scalar extension and quantity comparison commute on each quotient generator. -/
theorem QuantityType.comparisonIso_baseChange_tmul_mkQ (p : QuantityType k S J σ)
    {C C' : AffineCarriers R S J} (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ) (ops' : PrimitiveLinearInterpretation C' σ)
    (hp : h.Preserves ops ops') (A : Type u)
    [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    (x : p.generators.interpret C) :
    p.comparisonIso (h.baseChange A) (ops.baseChange A) (ops'.baseChange A)
        (h.preserves_baseChange ops ops' hp A)
        ((p.baseChangeIso C ops A).hom (1 ⊗ₜ[R] (p.differential.eval ops).range.mkQ x)) =
      (p.baseChangeIso C' ops' A).hom
        (1 ⊗ₜ[R] p.comparisonIso h ops ops' hp ((p.differential.eval ops).range.mkQ x)) := by
  rw [p.baseChangeIso_hom_tmul_mkQ, p.comparisonIso_mkQ, p.comparisonIso_mkQ,
    p.baseChangeIso_hom_tmul_mkQ]
  exact congrArg (p.differential.eval (ops'.baseChange A)).range.mkQ
    (h.onType_extensionUnit p.generators A x)

/-- The square for the actual related quantity type commutes as linear maps. -/
theorem QuantityType.comparisonIso_baseChange_naturality (p : QuantityType k S J σ)
    {C C' : AffineCarriers R S J} (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ) (ops' : PrimitiveLinearInterpretation C' σ)
    (hp : h.Preserves ops ops') (A : Type u)
    [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A] :
    (p.comparisonIso (h.baseChange A) (ops.baseChange A) (ops'.baseChange A)
        (h.preserves_baseChange ops ops' hp A)).toLinearMap.comp
        (p.baseChangeIso C ops A).hom.hom =
      (p.baseChangeIso C' ops' A).hom.hom.comp
        ((p.comparisonIso h ops ops' hp).toLinearMap.baseChange A) := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
      refine Submodule.Quotient.induction_on _ x ?_
      intro x
      have hs : a ⊗ₜ[R] (p.differential.eval ops).range.mkQ x =
          a • (1 ⊗ₜ[R] (p.differential.eval ops).range.mkQ x) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change p.comparisonIso (h.baseChange A) (ops.baseChange A) (ops'.baseChange A)
          (h.preserves_baseChange ops ops' hp A)
          ((p.baseChangeIso C ops A).hom (a ⊗ₜ[R] (p.differential.eval ops).range.mkQ x)) =
        (p.baseChangeIso C' ops' A).hom
          (((p.comparisonIso h ops ops' hp).toLinearMap.baseChange A)
            (a ⊗ₜ[R] (p.differential.eval ops).range.mkQ x))
      rw [hs]
      simp only [map_smul]
      exact congrArg (a • ·)
        (p.comparisonIso_baseChange_tmul_mkQ h ops ops' hp A x)

/-- The quotient naturality square evaluated on an arbitrary pure tensor. -/
theorem QuantityType.comparisonIso_baseChange_tmul (p : QuantityType k S J σ)
    {C C' : AffineCarriers R S J} (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ) (ops' : PrimitiveLinearInterpretation C' σ)
    (hp : h.Preserves ops ops') (A : Type u)
    [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    (a : A) (x : p.module C ops) :
    p.comparisonIso (h.baseChange A) (ops.baseChange A) (ops'.baseChange A)
        (h.preserves_baseChange ops ops' hp A)
        ((p.baseChangeIso C ops A).hom (a ⊗ₜ[R] x)) =
      (p.baseChangeIso C' ops' A).hom (a ⊗ₜ[R] p.comparisonIso h ops ops' hp x) := by
  exact congrArg (fun f => f (a ⊗ₜ[R] x))
    (p.comparisonIso_baseChange_naturality h ops ops' hp A)

namespace LinearInputType

/-- Positions in an ordered finite tensor. The recursive indexing retains
the head and tail decomposition of the written tensor syntax. -/
def TensorIndex : List (LinearInputType S J) → Type u
  | [] => PEmpty
  | _ :: ps => PUnit ⊕ TensorIndex ps

instance tensorIndexFintype (ps : List (LinearInputType S J)) : Fintype (TensorIndex ps) := by
  induction ps with
  | nil => exact inferInstanceAs (Fintype PEmpty)
  | cons p ps ih => exact inferInstanceAs (Fintype (PUnit ⊕ TensorIndex ps))

/-- The original written factor occupying each tensor position. -/
def tensorFactor : (ps : List (LinearInputType S J)) → TensorIndex ps → LinearInputType S J
  | [], i => PEmpty.elim i
  | p :: _, .inl _ => p
  | _ :: ps, .inr i => tensorFactor ps i

/-- The actual right-associated tensor with its terminal scalar evaluated on a tuple. -/
def finiteTensorPure (C : AffineCarriers R S J) :
    (ps : List (LinearInputType S J)) →
      (∀ i : TensorIndex ps, (tensorFactor ps i).interpret C) → (finiteTensor ps).interpret C
  | [], _ => (1 : R)
  | _ :: ps, x => x (.inl PUnit.unit) ⊗ₜ[R] finiteTensorPure C ps (fun i => x (.inr i))

/-- The written binary tensor interpretation is naturally the indexed tensor
product of exactly its factors. The nullary interpretation is the scalar ring. -/
def finiteTensorPiEquiv (C : AffineCarriers R S J) :
    (ps : List (LinearInputType S J)) →
      (finiteTensor ps).interpret C ≃ₗ[R]
        ⨂[R] i : TensorIndex ps, (tensorFactor ps i).interpret C
  | [] => (PiTensorProduct.isEmptyEquiv (R := R) (s := fun i => (tensorFactor [] i).interpret C)
      PEmpty).symm
  | p :: ps =>
      (TensorProduct.congr
        (PiTensorProduct.subsingletonEquiv (R := R)
          (s := fun _ : PUnit => p.interpret C) PUnit.unit).symm
        (finiteTensorPiEquiv C ps)).trans
          (PiTensorProduct.tmulEquivDep R
            (fun i : PUnit ⊕ TensorIndex ps => (tensorFactor (p :: ps) i).interpret C))

/-- The comparison sends the actual nested pure tensor to the indexed pure tensor. -/
theorem finiteTensorPiEquiv_pure (C : AffineCarriers R S J)
    (ps : List (LinearInputType S J))
    (x : ∀ i : TensorIndex ps, (tensorFactor ps i).interpret C) :
    finiteTensorPiEquiv C ps (finiteTensorPure C ps x) = PiTensorProduct.tprod R x := by
  induction ps with
  | nil =>
      apply (PiTensorProduct.isEmptyEquiv (R := R)
        (s := fun i => (tensorFactor [] i).interpret C) PEmpty).injective
      change (PiTensorProduct.isEmptyEquiv (R := R)
        (s := fun i => (tensorFactor [] i).interpret C) PEmpty)
          ((PiTensorProduct.isEmptyEquiv (R := R)
            (s := fun i => (tensorFactor [] i).interpret C) PEmpty).symm (1 : R)) = _
      rw [LinearEquiv.apply_symm_apply]
      exact (PiTensorProduct.isEmptyEquiv_apply_tprod PEmpty x).symm
  | cons p ps ih =>
      change (PiTensorProduct.tmulEquivDep R
          (fun i : PUnit ⊕ TensorIndex ps => (tensorFactor (p :: ps) i).interpret C))
        (((PiTensorProduct.subsingletonEquiv (R := R)
          (s := fun _ : PUnit => p.interpret C) PUnit.unit).symm (x (.inl PUnit.unit))) ⊗ₜ[R]
          (finiteTensorPiEquiv C ps (finiteTensorPure C ps (fun i => x (.inr i))))) = _
      rw [ih, PiTensorProduct.subsingletonEquiv_symm_apply']
      erw [PiTensorProduct.tmulEquivDep_apply]
      congr 1
      funext i
      cases i with
      | inl i => cases i; rfl
      | inr i => rfl

/-- Each written finite tensor has the multilinear universal property for
every value module, through the actual syntax interpretation. -/
def finiteTensorHomEquiv (C : AffineCarriers R S J)
    (ps : List (LinearInputType S J)) (N : Type u) [AddCommGroup N] [Module R N] :
    ((finiteTensor ps).interpret C →ₗ[R] N) ≃
      MultilinearMap R (fun i : TensorIndex ps => (tensorFactor ps i).interpret C) N :=
  ((finiteTensorPiEquiv C ps).arrowCongr (LinearEquiv.refl R N)).toEquiv.trans
    (PiTensorProduct.lift : _ ≃ₗ[R] _).toEquiv.symm

/-- The universal map evaluates on the original nested pure tensor. -/
theorem finiteTensorHomEquiv_apply (C : AffineCarriers R S J)
    (ps : List (LinearInputType S J)) (N : Type u) [AddCommGroup N] [Module R N]
    (f : (finiteTensor ps).interpret C →ₗ[R] N)
    (x : ∀ i : TensorIndex ps, (tensorFactor ps i).interpret C) :
    finiteTensorHomEquiv C ps N f x = f (finiteTensorPure C ps x) := by
  change f ((finiteTensorPiEquiv C ps).symm (PiTensorProduct.tprod R x)) = _
  rw [← finiteTensorPiEquiv_pure C ps x, LinearEquiv.symm_apply_apply]

/-- Carrier comparison acts factorwise on the actual nested pure tensor. -/
theorem onType_finiteTensorPure {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (ps : List (LinearInputType S J))
    (x : ∀ i : TensorIndex ps, (tensorFactor ps i).interpret C) :
    h.onType (finiteTensor ps) (finiteTensorPure C ps x) =
      finiteTensorPure C' ps (fun i => h.onType (tensorFactor ps i) (x i)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change h.onType p (x (.inl PUnit.unit)) ⊗ₜ[R]
        h.onType (finiteTensor ps) (finiteTensorPure C ps (fun i => x (.inr i))) = _
      rw [ih]
      rfl

/-- The indexed-tensor comparison commutes with the original carrier isomorphism. -/
theorem finiteTensorPiEquiv_naturality {C C' : AffineCarriers R S J}
    (h : CarrierIso C C') (ps : List (LinearInputType S J)) :
    (finiteTensorPiEquiv C' ps).toLinearMap.comp (h.onType (finiteTensor ps)).toLinearMap =
      (PiTensorProduct.congr (fun i => h.onType (tensorFactor ps i))).toLinearMap.comp
        (finiteTensorPiEquiv C ps).toLinearMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨z, rfl⟩ := (finiteTensorPiEquiv C ps).symm.surjective z
  have heq : (finiteTensorPiEquiv C' ps).toLinearMap.comp
      ((h.onType (finiteTensor ps)).toLinearMap.comp (finiteTensorPiEquiv C ps).symm.toLinearMap) =
      (PiTensorProduct.congr (fun i => h.onType (tensorFactor ps i))).toLinearMap := by
    apply PiTensorProduct.ext
    ext x
    change finiteTensorPiEquiv C' ps
        (h.onType (finiteTensor ps) ((finiteTensorPiEquiv C ps).symm (PiTensorProduct.tprod R x))) = _
    rw [← finiteTensorPiEquiv_pure C ps x, LinearEquiv.symm_apply_apply,
      onType_finiteTensorPure, finiteTensorPiEquiv_pure]
    exact (PiTensorProduct.congr_tprod (fun i => h.onType (tensorFactor ps i)) x).symm
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using congrArg (fun f => f z) heq

end LinearInputType

/-- A written input regarded as a quantity type with the zero relation. -/
def QuantityType.unrestricted (p : LinearInputType S J) : QuantityType k S J σ where
  relations := .scalar
  generators := p
  differential := .zero .scalar p

/-- The actual zero-relation quotient is the original written interpretation. -/
def QuantityType.unrestrictedIso (p : LinearInputType S J)
    (C : AffineCarriers R S J) (ops : PrimitiveLinearInterpretation C σ) :
    (QuantityType.unrestricted (k := k) (σ := σ) p).module C ops ≃ₗ[R] p.interpret C :=
  ((LinearExpression.eval ops (LinearExpression.zero (k := k) .scalar p)).range).quotEquivOfEqBot
    (LinearMap.range_zero)

/-- The quotient representative is taken to its original generator. -/
theorem QuantityType.unrestrictedIso_mkQ (p : LinearInputType S J)
    (C : AffineCarriers R S J) (ops : PrimitiveLinearInterpretation C σ)
    (x : p.interpret C) :
    QuantityType.unrestrictedIso (k := k) p C ops
      (((QuantityType.unrestricted (k := k) (σ := σ) p).differential.eval ops).range.mkQ x) = x := rfl

/-- The multilinear universal property also applies to the actual zero-relation
quotient of a written finite tensor quantity. -/
def QuantityType.finiteTensorHomEquiv (C : AffineCarriers R S J)
    (ops : PrimitiveLinearInterpretation C σ) (ps : List (LinearInputType S J))
    (N : Type u) [AddCommGroup N] [Module R N] :
    ((QuantityType.unrestricted (k := k) (σ := σ) (LinearInputType.finiteTensor ps)).module C ops →ₗ[R] N) ≃
      MultilinearMap R (fun i : LinearInputType.TensorIndex ps =>
        (LinearInputType.tensorFactor ps i).interpret C) N :=
  ((QuantityType.unrestrictedIso (k := k) (LinearInputType.finiteTensor ps) C ops).arrowCongr
    (LinearEquiv.refl R N)).toEquiv.trans (LinearInputType.finiteTensorHomEquiv C ps N)

/-- The quantity universal map evaluates on the quotient of the original nested tensor. -/
theorem QuantityType.finiteTensorHomEquiv_apply (C : AffineCarriers R S J)
    (ops : PrimitiveLinearInterpretation C σ) (ps : List (LinearInputType S J))
    (N : Type u) [AddCommGroup N] [Module R N]
    (f : (QuantityType.unrestricted (k := k) (σ := σ) (LinearInputType.finiteTensor ps)).module C ops →ₗ[R] N)
    (x : ∀ i : LinearInputType.TensorIndex ps, (LinearInputType.tensorFactor ps i).interpret C) :
    QuantityType.finiteTensorHomEquiv C ops ps N f x =
      f (((QuantityType.unrestricted (k := k) (σ := σ) (LinearInputType.finiteTensor ps)).differential.eval ops).range.mkQ
        (LinearInputType.finiteTensorPure C ps x)) := by
  change LinearInputType.finiteTensorHomEquiv C ps N
    (((QuantityType.unrestrictedIso (k := k) (LinearInputType.finiteTensor ps) C ops).arrowCongr
      (LinearEquiv.refl R N)) f) x = _
  rw [LinearInputType.finiteTensorHomEquiv_apply]
  rfl

end SHIGURE.StackQuantities
