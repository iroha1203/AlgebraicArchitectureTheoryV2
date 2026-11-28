import Formal.SHIGURE.Part2.StackQuantities.QuantityLaws
import Formal.SHIGURE.Part2.StackQuantities.CopyingTuplePartition
import Formal.SHIGURE.Part2.StackQuantities.ScalarLawPolynomial
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

/-! # Structure transport for the written quantity Laws

Implementation notes: the quantity comparison is induced on the original
relation quotients and small direct sum. No comparison of Law ideals is
included in the structure data. Set comparisons retain all copying rows.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open scoped TensorProduct BigOperators Classical

universe u

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S J : Type u} {σ : PrimitiveLinearSignature S J}
  {τ : PrimitiveSetSignature J} {C C' : AffineCarriers R S J}

/-- Definition 6.9: the comparison on the small family of quantity types. -/
def quantityComparison (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (Q : QuantitySignature k S J σ) : quantityModule ops Q ≃ₗ[R] quantityModule ops' Q :=
  DFinsupp.mapRange.linearEquiv (fun i => (Q.type i).comparisonIso h ops ops' hp)

/-- Comparison of the original quotient generators, before any scalar Law. -/
theorem quantityComparison_generator (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (Q : QuantitySignature k S J σ) (i : Q.Quantity)
    (x : (Q.type i).generators.interpret C) :
    quantityComparison h ops ops' hp Q (quantityGenerator ops Q i x) =
      quantityGenerator ops' Q i (h.onType (Q.type i).generators x) := by
  classical
  change DFinsupp.mapRange (fun j => (Q.type j).comparisonIso h ops ops' hp)
    (fun j => map_zero _) (DFinsupp.single i _) = DFinsupp.single i _
  rw [DFinsupp.mapRange_single]
  rfl

/-- Definition 6.9: `Sym(h_Q)` is obtained by the symmetric-algebra
universal property from the constructed quotient comparison. -/
def quantityCoordinateComparison (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (Q : QuantitySignature k S J σ) :
    SymmetricAlgebra R (quantityModule ops Q) ≃ₐ[R]
      SymmetricAlgebra R (quantityModule ops' Q) := by
  let e := quantityComparison h ops ops' hp Q
  let f := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R _).comp e.toLinearMap)
  let g := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R _).comp e.symm.toLinearMap)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply SymmetricAlgebra.algHom_ext
    ext x
    simp [f, g]
  · apply SymmetricAlgebra.algHom_ext
    ext x
    simp [f, g]

/-- The coordinate comparison carries the universal quantity to the
universal quantity on the actual comparison of its input module. -/
@[simp] theorem quantityCoordinateComparison_ι (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (Q : QuantitySignature k S J σ) (x : quantityModule ops Q) :
    quantityCoordinateComparison h ops ops' hp Q (SymmetricAlgebra.ι R _ x) =
      SymmetricAlgebra.ι R _ (quantityComparison h ops ops' hp Q x) := by
  exact SymmetricAlgebra.lift_ι_apply _ _

/-- The free module on a finite tuple is the tensor product of its free
set modules. This comparison permits every orthogonal-idempotent row. -/
def CarrierIso.onSetTuple (h : CarrierIso C C') {ι : Type*} [Fintype ι]
    (j : ι → J) : ((∀ i, C.setCarrier (j i)) →₀ R) ≃ₗ[R]
      ((∀ i, C'.setCarrier (j i)) →₀ R) := by
  classical
  exact PiTensorProduct.ofFinsuppEquiv'.symm ≪≫ₗ
    PiTensorProduct.congr (fun i => h.setIso (j i)) ≪≫ₗ
    PiTensorProduct.ofFinsuppEquiv'

/-- The tuple comparison has the product of the original row coefficients,
so its coefficients are the actual common-refinement weights. -/
theorem CarrierIso.onSetTuple_single_coeff (h : CarrierIso C C')
    {ι : Type*} [Fintype ι] (j : ι → J)
    (x : ∀ i, C.setCarrier (j i)) (y : ∀ i, C'.setCarrier (j i)) :
    h.onSetTuple j (Finsupp.single x 1) y =
      ∏ i, h.setIso (j i) (Finsupp.single (x i) 1) (y i) := by
  classical
  have hs : (PiTensorProduct.ofFinsuppEquiv' (R := R)).symm
      (Finsupp.single x 1) =
      PiTensorProduct.tprod R (fun i => Finsupp.single (x i) 1) := by
    apply (PiTensorProduct.ofFinsuppEquiv' (R := R)).injective
    simp
  simp only [CarrierIso.onSetTuple, LinearEquiv.trans_apply, hs,
    PiTensorProduct.congr_tprod, PiTensorProduct.ofFinsuppEquiv'_apply_apply]

/-- Ordinary preservation of the primitive set maps means preservation of
their free multilinearizations. No term or Law semantics occurs here. -/
def CarrierIso.PreservesSetOperations (h : CarrierIso C C')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ) : Prop :=
  ∀ o (γ : ∀ i, C.setCarrier (τ.input o i)),
    h.setIso (τ.output o) (Finsupp.single (setOps.map o γ) 1) =
      Finsupp.lmapDomain R R (setOps'.map o)
        (h.onSetTuple (ι := Fin (τ.arity o)) (fun i => τ.input o i) (Finsupp.single γ 1))

/-- The admissible tuples are genuine structure relations, represented by
the submodule on their basis vectors before applying any quantity. -/
def admissibleTupleModule {ι : Type*} (D : ι → Type u)
    (allowed : Set (∀ i, D i)) : Submodule R ((∀ i, D i) →₀ R) :=
  Submodule.span R {v | ∃ γ ∈ allowed, v = Finsupp.single γ 1}

/-- Preservation of specified Law-input subsets is imposed on the ordinary
free tuple modules, independently of quantity values and residual ideals. -/
def CarrierIso.PreservesAllowedTuples (h : CarrierIso C C')
    {ι : Type*} [Fintype ι] (j : ι → J)
    (allowed : Set (∀ i, C.setCarrier (j i)))
    (allowed' : Set (∀ i, C'.setCarrier (j i))) : Prop :=
  (admissibleTupleModule (R := R) _ allowed).map (h.onSetTuple j).toLinearMap =
    admissibleTupleModule (R := R) _ allowed'

/-- Multiplication respects equality on an idempotent component. -/
private theorem idempotent_mul_mul {A : Type u} [CommRing A] {u : A}
    (hu : IsIdempotentElem u) (a b : A) : u * (a * b) = (u * a) * (u * b) := by
  calc
    u * (a * b) = (u * u) * (a * b) := by rw [hu]
    _ = (u * a) * (u * b) := by ring

/-- Local equality on one idempotent component passes through a finite
product; this is the primitive free-set multilinearization calculation. -/
theorem idempotent_mul_prod_congr {A : Type u} {ι : Type*} [CommRing A]
    {u : A} (hu : IsIdempotentElem u) (s : Finset ι) (a b : ι → A)
    (hab : ∀ i ∈ s, u * a i = u * b i) :
    u * ∏ i ∈ s, a i = u * ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      rw [idempotent_mul_mul hu, idempotent_mul_mul hu, hab i (Finset.mem_insert_self i s),
        ih (fun j hj => hab j (Finset.mem_insert_of_mem hj))]

/-- On any component where every row is a basis vector, the free tuple
comparison is the corresponding tuple basis vector. -/
theorem CarrierIso.onSetTuple_local (h : CarrierIso C C')
    {ι : Type*} [Fintype ι] (j : ι → J) {u : R}
    (hu : IsIdempotentElem u) (x : ∀ i, C.setCarrier (j i))
    (y : ∀ i, C'.setCarrier (j i))
    (hxy : ∀ i, u • h.setIso (j i) (Finsupp.single (x i) 1) =
      u • Finsupp.single (y i) 1) :
    u • h.onSetTuple j (Finsupp.single x 1) = u • Finsupp.single y 1 := by
  classical
  ext z
  simp only [Finsupp.smul_apply, smul_eq_mul, CarrierIso.onSetTuple_single_coeff]
  have hz := idempotent_mul_prod_congr hu Finset.univ
    (fun i => h.setIso (j i) (Finsupp.single (x i) 1) (z i))
    (fun i => Finsupp.single (y i) (1 : R) (z i))
    (fun i _ => congrArg (fun f => f (z i)) (hxy i))
  rw [hz]
  have hs : (∏ i, Finsupp.single (y i) (1 : R) (z i)) =
      Finsupp.single y (1 : R) z := by
    by_cases he : y = z
    · subst z
      simp
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
        simpa only [funext_iff, not_forall] using he
      rw [Finsupp.single_eq_of_ne (Ne.symm he)]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Finsupp.single_eq_of_ne hi.symm
  rw [hs]

/-- Ordinary preservation of a primitive set map supplies its equality on
every idempotent component; arbitrary higher terms are not assumed. -/
theorem CarrierIso.primitiveSet_local (h : CarrierIso C C')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hp : h.PreservesSetOperations setOps setOps') {u : R}
    (hu : IsIdempotentElem u) (o : τ.Symbol)
    (x : ∀ i, C.setCarrier (τ.input o i))
    (y : ∀ i, C'.setCarrier (τ.input o i))
    (hxy : ∀ i, u • h.setIso (τ.input o i) (Finsupp.single (x i) 1) =
      u • Finsupp.single (y i) 1) :
    u • h.setIso (τ.output o) (Finsupp.single (setOps.map o x) 1) =
      u • Finsupp.single (setOps'.map o y) 1 := by
  rw [hp o x, ← map_smul, h.onSetTuple_local _ hu x y hxy, map_smul]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Definition 6.9: actual set terms commute locally with structure
comparison, by induction on the written primitive set operations. -/
theorem SetInputTerm.comparison_local (h : CarrierIso C C')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hp : h.PreservesSetOperations setOps setOps') {u : R}
    (hu : IsIdempotentElem u) {V : LawInputs S J} {j : J}
    (e : SetInputTerm τ V j)
    (x : ∀ i, C.setCarrier (V.setType i))
    (y : ∀ i, C'.setCarrier (V.setType i))
    (hxy : ∀ i, u • h.setIso (V.setType i) (Finsupp.single (x i) 1) =
      u • Finsupp.single (y i) 1) :
    u • h.setIso j (Finsupp.single (e.eval setOps x) 1) =
      u • Finsupp.single (e.eval setOps' y) 1 := by
  induction e with
  | «variable» i => exact hxy i
  | primitive o args ih => exact h.primitiveSet_local setOps setOps' hp hu o _ _ ih

/-- Extension of written linear-expression comparison to the coefficient
algebra used in actual Law inputs. -/
private theorem comparison_extended_linear (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    {p q : LinearInputType S J} (e : LinearExpression (k := k) S J σ p q)
    (A : Type u) [CommRing A] [Algebra R A] (x : ExtendedInput (C := C) A p) :
    (h.onType q).toLinearMap.baseChange A ((e.eval ops).baseChange A x) =
      (e.eval ops').baseChange A ((h.onType p).toLinearMap.baseChange A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
      have he := congrArg (fun f => f x) (e.comparison_naturality h ops ops' hp)
      exact congrArg (fun z => a ⊗ₜ[R] z) he
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extension comparisons preserve the canonical base-change tensor
comparison on arbitrary whole input modules. -/
private theorem comparison_extended_tensor (h : CarrierIso C C')
    (p q : LinearInputType S J) (A : Type u) [CommRing A] [Algebra R A]
    (x : ExtendedInput (C := C) A p) (y : ExtendedInput (C := C) A q) :
    (h.onType (.tensor p q)).toLinearMap.baseChange A
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R A _ _).symm (x ⊗ₜ[A] y)) =
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A _ _).symm
      (((h.onType p).toLinearMap.baseChange A x) ⊗ₜ[A]
        ((h.onType q).toLinearMap.baseChange A y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | tmul b y => rfl
      | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

/-- Tensor multiplication respects equalities on an idempotent component.
The coefficient remains in the original base ring. -/
private theorem idempotent_tmul_congr {A M N : Type u} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    {u : R} (hu : IsIdempotentElem u) {x x' : M} {y y' : N}
    (hx : u • x = u • x') (hy : u • y = u • y') :
    u • (x ⊗ₜ[A] y) = u • (x' ⊗ₜ[A] y') := by
  have ht (a : M) (b : N) :
      u • (a ⊗ₜ[A] b) = (u • a) ⊗ₜ[A] (u • b) := by
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    rw [hu]
  rw [ht, hx, hy, ← ht]

/-- Definition 6.9: naturality of the actual typed module AST on each
component of the finite copying-row refinement. -/
theorem ModuleInputTerm.comparison_local (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps')
    {V : LawInputs S J} {p : LinearInputType S J}
    (e : ModuleInputTerm (k := k) (σ := σ) τ V p)
    (A : Type u) [CommRing A] [Algebra R A] {u : R}
    (hu : IsIdempotentElem u) (v : ActualLawInput C V A) (v' : ActualLawInput C' V A)
    (hs : ∀ i, u • h.setIso (V.setType i) (Finsupp.single (v.1 i) 1) =
      u • Finsupp.single (v'.1 i) 1)
    (hm : ∀ i, (h.onType (V.moduleType i)).toLinearMap.baseChange A (v.2 i) = v'.2 i) :
    u • (h.onType p).toLinearMap.baseChange A (e.eval ops setOps A v) =
      u • e.eval ops' setOps' A v' := by
  induction e with
  | «variable» i => exact congrArg (fun z => u • z) (hm i)
  | scalar a => rfl
  | setGenerator t =>
      have he := t.comparison_local h setOps setOps' hset hu v.1 v'.1 hs
      have he' := congrArg (fun z => (1 : A) ⊗ₜ[R] z) he
      simpa only [TensorProduct.tmul_smul] using he'
  | linear f e ih =>
      change u • ((h.onType _).toLinearMap.baseChange A)
        (((f.eval ops).baseChange A) _) = _
      rw [comparison_extended_linear h ops ops' hp f]
      change u • ((f.eval ops').baseChange A
        ((h.onType _).toLinearMap.baseChange A (e.eval ops setOps A v))) =
          u • ((f.eval ops').baseChange A (e.eval ops' setOps' A v'))
      simpa only [LinearMap.map_smul_of_tower] using
        congrArg ((f.eval ops').baseChange A) ih
  | @tensor p q e f he hf =>
      change u • ((h.onType (.tensor p q)).toLinearMap.baseChange A)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A _ _).symm
          (_ ⊗ₜ[A] _)) = _
      rw [comparison_extended_tensor]
      change u • (TensorProduct.AlgebraTensorModule.distribBaseChange R A
        (p.interpret C') (q.interpret C')).symm
          (((h.onType p).toLinearMap.baseChange A (e.eval ops setOps A v)) ⊗ₜ[A]
            ((h.onType q).toLinearMap.baseChange A (f.eval ops setOps A v))) =
        u • (TensorProduct.AlgebraTensorModule.distribBaseChange R A
          (p.interpret C') (q.interpret C')).symm
            (e.eval ops' setOps' A v' ⊗ₜ[A] f.eval ops' setOps' A v')
      let d := ((TensorProduct.AlgebraTensorModule.distribBaseChange R A
        (p.interpret C') (q.interpret C')).symm.toLinearMap).restrictScalars R
      have hd := congrArg d (idempotent_tmul_congr hu he hf)
      rw [map_smul, map_smul] at hd
      exact hd
  | add e f he hf =>
      change u • ((h.onType _).toLinearMap.baseChange A
        (e.eval ops setOps A v + f.eval ops setOps A v)) =
          u • (e.eval ops' setOps' A v' + f.eval ops' setOps' A v')
      simp only [map_add, smul_add, he, hf]

/-- The actual quantity evaluation commutes with the constructed
comparison on relation quotients, after arbitrary coefficient extension. -/
theorem extendedQuantity_comparison (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (Q : QuantitySignature k S J σ) (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops' Q A) (i : Q.Quantity)
    (x : ExtendedInput (C := C) A (Q.type i).generators) :
    extendedQuantity ops Q A (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) i x =
      extendedQuantity ops' Q A q i
        ((h.onType (Q.type i).generators).toLinearMap.baseChange A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
      change a * q (quantityComparison h ops ops' hp Q (quantityGenerator ops Q i x)) =
        a * q (quantityGenerator ops' Q i (h.onType (Q.type i).generators x))
      rw [quantityComparison_generator]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Definition 6.9: scalar Law syntax preserves the comparison on each
idempotent component. Repeated occurrences and products use idempotence. -/
theorem ScalarLawTerm.comparison_local (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (Q : QuantitySignature k S J σ)
    {V : LawInputs S J} (e : ScalarLawTerm τ V Q)
    (A : Type u) [CommRing A] [Algebra R A] {u : R}
    (hu : IsIdempotentElem u) (q : QuantityCandidate ops' Q A)
    (v : ActualLawInput C V A) (v' : ActualLawInput C' V A)
    (hs : ∀ i, u • h.setIso (V.setType i) (Finsupp.single (v.1 i) 1) =
      u • Finsupp.single (v'.1 i) 1)
    (hm : ∀ i, (h.onType (V.moduleType i)).toLinearMap.baseChange A (v.2 i) = v'.2 i) :
    u • e.eval ops setOps Q A (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) v =
      u • e.eval ops' setOps' Q A q v' := by
  have huA : IsIdempotentElem (algebraMap R A u) := by
    change algebraMap R A u * algebraMap R A u = algebraMap R A u
    rw [← map_mul, hu]
  induction e with
  | scalar a => rfl
  | quantity i arg =>
      change u • extendedQuantity ops Q A _ i (arg.eval ops setOps A v) =
        u • extendedQuantity ops' Q A q i (arg.eval ops' setOps' A v')
      rw [extendedQuantity_comparison]
      have he := arg.comparison_local h ops ops' hp setOps setOps' hset A hu v v' hs hm
      simpa only [map_smul] using congrArg (extendedQuantity ops' Q A q i) he
  | add e f he hf =>
      change u • (e.eval ops setOps Q A _ v + f.eval ops setOps Q A _ v) =
        u • (e.eval ops' setOps' Q A q v' + f.eval ops' setOps' Q A q v')
      rw [smul_add, smul_add, he, hf]
  | mul e f he hf =>
      change u • (e.eval ops setOps Q A _ v * f.eval ops setOps Q A _ v) =
        u • (e.eval ops' setOps' Q A q v' * f.eval ops' setOps' Q A q v')
      simp only [Algebra.smul_def] at he hf ⊢
      rw [idempotent_mul_mul huA, idempotent_mul_mul huA, he, hf]
  | neg e he =>
      change u • (-e.eval ops setOps Q A _ v) = u • (-e.eval ops' setOps' Q A q v')
      simpa only [smul_neg] using congrArg Neg.neg he

/-- An admissible tuple submodule has zero coefficient at every tuple
outside the declared structure relation. -/
theorem admissibleTupleModule_coeff_eq_zero {ι : Type*} (D : ι → Type u)
    (allowed : Set (∀ i, D i)) {v : (∀ i, D i) →₀ R}
    (hv : v ∈ admissibleTupleModule (R := R) D allowed) (γ : ∀ i, D i)
    (hγ : γ ∉ allowed) : v γ = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨δ, hδ, rfl⟩ := hv
      exact Finsupp.single_eq_of_ne (fun h => hγ (h ▸ hδ))
  | zero => rfl
  | add x y hx hy ihx ihy => simp only [Finsupp.add_apply, ihx, ihy, add_zero]
  | smul a x hx ih => simp only [Finsupp.smul_apply, ih, smul_zero]

/-- A transported allowed tuple has no coefficient outside the target
structure relation. This conclusion precedes every Law evaluation. -/
theorem CarrierIso.allowedTuple_coeff_eq_zero (h : CarrierIso C C')
    {ι : Type*} [Fintype ι] (j : ι → J)
    (allowed : Set (∀ i, C.setCarrier (j i)))
    (allowed' : Set (∀ i, C'.setCarrier (j i)))
    (hp : h.PreservesAllowedTuples j allowed allowed')
    (x : ∀ i, C.setCarrier (j i)) (hx : x ∈ allowed)
    (y : ∀ i, C'.setCarrier (j i)) (hy : y ∉ allowed') :
    h.onSetTuple j (Finsupp.single x 1) y = 0 := by
  apply admissibleTupleModule_coeff_eq_zero _ allowed' _ y hy
  rw [← hp]
  exact Submodule.mem_map.mpr ⟨Finsupp.single x 1,
    Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩

/-- Transport the chosen actual input generators through the original
structure comparison, retaining their index sets and finite supports. -/
def InputGenerators.comparison {V : LawInputs S J} (G : InputGenerators C V)
    (h : CarrierIso C C') : InputGenerators C' V where
  Index := G.Index
  vector i a := h.onType (V.moduleType i) (G.vector i a)

/-- Transported generating families span because the original comparison
on each whole module is a linear equivalence. -/
theorem InputGenerators.comparison_spans {V : LawInputs S J} (G : InputGenerators C V)
    (h : CarrierIso C C') (hG : G.Spans) : (G.comparison h).Spans := by
  intro i
  change Submodule.span R (Set.range (fun a => h.onType (V.moduleType i) (G.vector i a))) = ⊤
  rw [show Set.range (fun a => h.onType (V.moduleType i) (G.vector i a)) =
    (h.onType (V.moduleType i)) '' Set.range (G.vector i) from Set.range_comp _ _]
  change Submodule.span R ((h.onType (V.moduleType i)).toLinearMap '' Set.range (G.vector i)) = ⊤
  rw [← Submodule.map_span, hG i, Submodule.map_top]
  exact LinearEquiv.range _

/-- Coefficient naturality and structure naturality commute on the actual
scalar AST; the premise identifies the two independently given candidates. -/
theorem ScalarLawTerm.comparison_map_local (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (Q : QuantitySignature k S J σ)
    {V : LawInputs S J} (e : ScalarLawTerm τ V Q)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (q : QuantityCandidate ops Q A) (q' : QuantityCandidate ops' Q B)
    (hq : f.toLinearMap.comp q = q'.comp (quantityComparison h ops ops' hp Q).toLinearMap)
    {u : R} (hu : IsIdempotentElem u)
    (v : ActualLawInput C V A) (v' : ActualLawInput C' V B)
    (hs : ∀ i, u • h.setIso (V.setType i) (Finsupp.single (v.1 i) 1) =
      u • Finsupp.single (v'.1 i) 1)
    (hm : ∀ i, (h.onType (V.moduleType i)).toLinearMap.baseChange B
      (mapExtended f (v.2 i)) = v'.2 i) :
    u • f (e.eval ops setOps Q A q v) = u • e.eval ops' setOps' Q B q' v' := by
  rw [ScalarLawTerm.eval_map, hq]
  exact e.comparison_local h ops ops' hp setOps setOps' hset Q B hu q'
    (v.1, fun i => mapExtended f (v.2 i)) v' hs hm

/-- The original formal residual transforms on an idempotent component,
using the transported actual generators and the same written Law syntax. -/
theorem formalResidual_comparison_local (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (Q : QuantitySignature k S J σ)
    (W : WrittenQuantityLaws τ Q)
    (allowed : ∀ l, Set (∀ i, C.setCarrier ((W.inputs l).setType i)))
    (allowed' : ∀ l, Set (∀ i, C'.setCarrier ((W.inputs l).setType i)))
    (G : ∀ l, InputGenerators C (W.inputs l)) (l : W.Law)
    (γ : {γ // γ ∈ allowed l}) (γ' : {γ // γ ∈ allowed' l})
    (F : FormalSupport (G l)) {u : R} (hu : IsIdempotentElem u)
    (hs : ∀ i, u • h.setIso ((W.inputs l).setType i) (Finsupp.single (γ.val i) 1) =
      u • Finsupp.single (γ'.val i) 1) :
    u • MvPolynomial.map (quantityCoordinateComparison h ops ops' hp Q).toRingHom
      (formalResidual ops setOps Q (W.instantiate C allowed) G l γ F) =
    u • formalResidual ops' setOps' Q (W.instantiate C' allowed')
      (fun l => (G l).comparison h) l γ' F := by
  classical
  let Bs := SymmetricAlgebra R (quantityModule ops Q)
  let Bt := SymmetricAlgebra R (quantityModule ops' Q)
  let Ps := MvPolynomial (FormalVariable (G l) F) Bs
  let Pt := MvPolynomial (FormalVariable (G l) F) Bt
  let ψ := quantityCoordinateComparison h ops ops' hp Q
  let f : Ps →ₐ[R] Pt := MvPolynomial.mapAlgHom ψ.toAlgHom
  let qs : QuantityCandidate ops Q Ps :=
    (IsScalarTower.toAlgHom R Bs Ps).toLinearMap.comp (SymmetricAlgebra.ι R _)
  let qt : QuantityCandidate ops' Q Pt :=
    (IsScalarTower.toAlgHom R Bt Pt).toLinearMap.comp (SymmetricAlgebra.ι R _)
  let vs : ActualLawInput C (W.inputs l) Ps :=
    (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a.val)
  let vt : ActualLawInput C' (W.inputs l) Pt :=
    (γ'.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R]
      ((G l).comparison h).vector i a.val)
  have hq : f.toLinearMap.comp qs = qt.comp (quantityComparison h ops ops' hp Q).toLinearMap := by
    apply LinearMap.ext
    intro x
    change MvPolynomial.map ψ.toRingHom (MvPolynomial.C (SymmetricAlgebra.ι R _ x)) =
      MvPolynomial.C (SymmetricAlgebra.ι R _ (quantityComparison h ops ops' hp Q x))
    rw [MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (quantityCoordinateComparison_ι h ops ops' hp Q x)
  have hm : ∀ i, (h.onType ((W.inputs l).moduleType i)).toLinearMap.baseChange Pt
      (mapExtended f (vs.2 i)) = vt.2 i := by
    intro i
    change (h.onType _).toLinearMap.baseChange Pt (mapExtended f (∑ a : {a // a ∈ F i},
      MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a.val)) = _
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    change f (MvPolynomial.X ⟨i, a⟩) ⊗ₜ[R] h.onType _ ((G l).vector i a.val) =
      MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] h.onType _ ((G l).vector i a.val)
    rw [show f (MvPolynomial.X ⟨i, a⟩) = MvPolynomial.X ⟨i, a⟩ from MvPolynomial.map_X _ _]
  have hl := (W.left l).comparison_map_local h ops ops' hp setOps setOps' hset Q
    f qs qt hq hu vs vt hs hm
  have hr := (W.right l).comparison_map_local h ops ops' hp setOps setOps' hset Q
    f qs qt hq hu vs vt hs hm
  change u • f ((W.left l).eval ops setOps Q Ps qs vs -
      (W.right l).eval ops setOps Q Ps qs vs) =
    u • ((W.left l).eval ops' setOps' Q Pt qt vt -
      (W.right l).eval ops' setOps' Q Pt qt vt)
  rw [map_sub, smul_sub, smul_sub, hl, hr]

/-- The finite copying-row partition interpolates an actual quantity
application, by the whole-input module comparison already proved above. -/
theorem quantityApplication_comparison_partition (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (Q : QuantitySignature k S J σ)
    {V : LawInputs S J} (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops' Q A) (v : ActualLawInput C V A)
    {ι : Type u} [Fintype ι] (w : ι → R) (hw : CompleteOrthogonalIdempotents w)
    (v' : ι → ActualLawInput C' V A)
    (hs : ∀ c i, w c • h.setIso (V.setType i) (Finsupp.single (v.1 i) 1) =
      w c • Finsupp.single ((v' c).1 i) 1)
    (hm : ∀ c i, (h.onType (V.moduleType i)).toLinearMap.baseChange A (v.2 i) = (v' c).2 i)
    (i : Q.Quantity) (arg : ModuleInputTerm (k := k) (σ := σ) τ V (Q.type i).generators) :
    extendedQuantity ops Q A (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) i
      (arg.eval ops setOps A v) =
    ∑ c, algebraMap R A (w c) *
      extendedQuantity ops' Q A q i (arg.eval ops' setOps' A (v' c)) := by
  have hc (c : ι) : w c • extendedQuantity ops Q A
      (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) i (arg.eval ops setOps A v) =
      w c • extendedQuantity ops' Q A q i (arg.eval ops' setOps' A (v' c)) := by
    rw [extendedQuantity_comparison]
    have he := arg.comparison_local h ops ops' hp setOps setOps' hset A (hw.idem c)
      v (v' c) (hs c) (hm c)
    simpa only [map_smul] using congrArg (extendedQuantity ops' Q A q i) he
  calc
    _ = ∑ c, w c • extendedQuantity ops Q A
        (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) i (arg.eval ops setOps A v) := by
      rw [← Finset.sum_smul, hw.complete, one_smul]
    _ = _ := by simp_rw [hc, Algebra.smul_def]


/-- Definition 6.9: the actual scalar AST is patched by the finite
common partition. Its polynomial in quantity occurrences is constructed from
syntax and the existing clopen-polynomial theorem is applied to that polynomial. -/
theorem ScalarLawTerm.comparison_partition (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (Q : QuantitySignature k S J σ)
    {V : LawInputs S J} (e : ScalarLawTerm τ V Q)
    (A : Type u) [CommRing A] [Algebra R A]
    (q : QuantityCandidate ops' Q A) (v : ActualLawInput C V A)
    {ι : Type u} [Fintype ι] (w : ι → R) (hw : CompleteOrthogonalIdempotents w)
    (v' : ι → ActualLawInput C' V A)
    (hs : ∀ c i, w c • h.setIso (V.setType i) (Finsupp.single (v.1 i) 1) =
      w c • Finsupp.single ((v' c).1 i) 1)
    (hm : ∀ c i, (h.onType (V.moduleType i)).toLinearMap.baseChange A (v.2 i) = (v' c).2 i) :
    e.eval ops setOps Q A (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) v =
      ∑ c, algebraMap R A (w c) * e.eval ops' setOps' Q A q (v' c) := by
  apply e.eval_eq_sum_of_leafEvaluation ops setOps ops' setOps' A
    (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) v
    (fun c => algebraMap R A (w c)) (hw.map (algebraMap R A)) (fun _ => q) v'
  apply e.leafEvaluation_eq_sum_of_quantity ops setOps ops' setOps' A
    (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) v
    (fun c => algebraMap R A (w c)) (fun _ => q) v'
  exact quantityApplication_comparison_partition h ops ops' hp setOps setOps' hset Q A q v
    w hw v' hs hm

/-- Coefficient changes and the finite clopen comparison commute on the
original scalar syntax, with all quantity-leaf comparisons derived above. -/
theorem ScalarLawTerm.comparison_map_partition (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (Q : QuantitySignature k S J σ)
    {V : LawInputs S J} (e : ScalarLawTerm τ V Q)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (q : QuantityCandidate ops Q A) (q' : QuantityCandidate ops' Q B)
    (hq : f.toLinearMap.comp q = q'.comp (quantityComparison h ops ops' hp Q).toLinearMap)
    (v : ActualLawInput C V A) {ι : Type u} [Fintype ι]
    (w : ι → R) (hw : CompleteOrthogonalIdempotents w) (v' : ι → ActualLawInput C' V B)
    (hs : ∀ c i, w c • h.setIso (V.setType i) (Finsupp.single (v.1 i) 1) =
      w c • Finsupp.single ((v' c).1 i) 1)
    (hm : ∀ c i, (h.onType (V.moduleType i)).toLinearMap.baseChange B
      (mapExtended f (v.2 i)) = (v' c).2 i) :
    f (e.eval ops setOps Q A q v) =
      ∑ c, algebraMap R B (w c) * e.eval ops' setOps' Q B q' (v' c) := by
  rw [ScalarLawTerm.eval_map, hq]
  exact e.comparison_partition h ops ops' hp setOps setOps' hset Q B q'
    (v.1, fun i => mapExtended f (v.2 i)) w hw v' hs hm

/-- Definition 6.9: the actual formal residual is the finite clopen sum
of opposite actual formal residuals. Every target tuple is an inhabitant of
the original allowed input subset, and the actual AST polynomial is used. -/
theorem formalResidual_comparison_partition (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (Q : QuantitySignature k S J σ)
    (W : WrittenQuantityLaws τ Q)
    (allowed : ∀ l, Set (∀ i, C.setCarrier ((W.inputs l).setType i)))
    (allowed' : ∀ l, Set (∀ i, C'.setCarrier ((W.inputs l).setType i)))
    (G : ∀ l, InputGenerators C (W.inputs l)) (l : W.Law)
    (γ : {γ // γ ∈ allowed l}) (F : FormalSupport (G l))
    {ι : Type u} [Fintype ι] (w : ι → R) (hw : CompleteOrthogonalIdempotents w)
    (γ' : ι → {δ // δ ∈ allowed' l})
    (hs : ∀ c i, w c • h.setIso ((W.inputs l).setType i) (Finsupp.single (γ.val i) 1) =
      w c • Finsupp.single ((γ' c).val i) 1) :
    MvPolynomial.map (quantityCoordinateComparison h ops ops' hp Q).toRingHom
      (formalResidual ops setOps Q (W.instantiate C allowed) G l γ F) =
    ∑ c, w c • formalResidual ops' setOps' Q (W.instantiate C' allowed')
      (fun l => (G l).comparison h) l (γ' c) F := by
  classical
  let Bs := SymmetricAlgebra R (quantityModule ops Q)
  let Bt := SymmetricAlgebra R (quantityModule ops' Q)
  let Ps := MvPolynomial (FormalVariable (G l) F) Bs
  let Pt := MvPolynomial (FormalVariable (G l) F) Bt
  let ψ := quantityCoordinateComparison h ops ops' hp Q
  let f : Ps →ₐ[R] Pt := MvPolynomial.mapAlgHom ψ.toAlgHom
  let qs : QuantityCandidate ops Q Ps :=
    (IsScalarTower.toAlgHom R Bs Ps).toLinearMap.comp (SymmetricAlgebra.ι R _)
  let qt : QuantityCandidate ops' Q Pt :=
    (IsScalarTower.toAlgHom R Bt Pt).toLinearMap.comp (SymmetricAlgebra.ι R _)
  let vs : ActualLawInput C (W.inputs l) Ps :=
    (γ.val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a.val)
  let vt (c : ι) : ActualLawInput C' (W.inputs l) Pt :=
    ((γ' c).val, fun i => ∑ a : {a // a ∈ F i}, MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R]
      ((G l).comparison h).vector i a.val)
  have hq : f.toLinearMap.comp qs = qt.comp (quantityComparison h ops ops' hp Q).toLinearMap := by
    apply LinearMap.ext
    intro x
    change MvPolynomial.map ψ.toRingHom (MvPolynomial.C (SymmetricAlgebra.ι R _ x)) =
      MvPolynomial.C (SymmetricAlgebra.ι R _ (quantityComparison h ops ops' hp Q x))
    rw [MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (quantityCoordinateComparison_ι h ops ops' hp Q x)
  have hm : ∀ c i, (h.onType ((W.inputs l).moduleType i)).toLinearMap.baseChange Pt
      (mapExtended f (vs.2 i)) = (vt c).2 i := by
    intro c i
    change (h.onType _).toLinearMap.baseChange Pt (mapExtended f (∑ a : {a // a ∈ F i},
      MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] (G l).vector i a.val)) = _
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    change f (MvPolynomial.X ⟨i, a⟩) ⊗ₜ[R] h.onType _ ((G l).vector i a.val) =
      MvPolynomial.X ⟨i, a⟩ ⊗ₜ[R] h.onType _ ((G l).vector i a.val)
    rw [show f (MvPolynomial.X ⟨i, a⟩) = MvPolynomial.X ⟨i, a⟩ from MvPolynomial.map_X _ _]
  have hl := (W.left l).comparison_map_partition h ops ops' hp setOps setOps' hset Q
    f qs qt hq vs w hw vt hs hm
  have hr := (W.right l).comparison_map_partition h ops ops' hp setOps setOps' hset Q
    f qs qt hq vs w hw vt hs hm
  change f ((W.left l).eval ops setOps Q Ps qs vs -
      (W.right l).eval ops setOps Q Ps qs vs) =
    ∑ c, w c • ((W.left l).eval ops' setOps' Q Pt qt (vt c) -
      (W.right l).eval ops' setOps' Q Pt qt (vt c))
  rw [map_sub, hl, hr, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Algebra.smul_def, mul_sub]


/-- Remove empty clopen pieces without choosing any point or nonzero
coefficient; this is valid even when the resulting finite index is empty. -/
private theorem complete_orthogonal_idempotents_nonzero {ι : Type u} [Fintype ι]
    (w : ι → R) (hw : CompleteOrthogonalIdempotents w)
    [DecidablePred (fun c => w c ≠ 0)] :
    CompleteOrthogonalIdempotents (fun c : {c // w c ≠ 0} => w c.val) := by
  classical
  refine ⟨⟨fun c => hw.idem c.val,
    fun c d hcd => hw.ortho (fun h => hcd (Subtype.ext h))⟩, ?_⟩
  have hs := Fintype.sum_subtype_add_sum_subtype (fun c : ι => w c ≠ 0) w
  have hz : (∑ c : {c : ι // ¬ w c ≠ 0}, w c.val) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    exact not_not.mp c.property
  rw [hz, add_zero] at hs
  exact hs.trans hw.complete

/-- Definition 6.9: every mapped residual coefficient belongs to the
opposite Law ideal. The partition is generated from the written finite tuple
of copying rows; only primitive operations and admissible inputs are saved. -/
theorem residualIdeal_comparison_map_le (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps') (hcopy : h.PreservesCopying)
    (Q : QuantitySignature k S J σ) (W : WrittenQuantityLaws τ Q)
    (allowed : ∀ l, Set (∀ i, C.setCarrier ((W.inputs l).setType i)))
    (allowed' : ∀ l, Set (∀ i, C'.setCarrier ((W.inputs l).setType i)))
    (hallowed : ∀ l, h.PreservesAllowedTuples (W.inputs l).setType (allowed l) (allowed' l))
    (G : ∀ l, InputGenerators C (W.inputs l)) :
    (residualIdeal ops setOps Q (W.instantiate C allowed) G).map
      (quantityCoordinateComparison h ops ops' hp Q).toRingHom ≤
    residualIdeal ops' setOps' Q (W.instantiate C' allowed') (fun l => (G l).comparison h) := by
  classical
  let ψ := quantityCoordinateComparison h ops ops' hp Q
  let I := residualIdeal ops' setOps' Q (W.instantiate C' allowed')
    (fun l => (G l).comparison h)
  rw [Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  rintro a ⟨l, γ, F, m, rfl⟩
  change ψ (MvPolynomial.coeff m
    (formalResidual ops setOps Q (W.instantiate C allowed) G l γ F)) ∈ I
  letI : DecidableEq (Fin (W.inputs l).setArity) := fun _ _ => Classical.propDecidable _
  let rows (i : Fin (W.inputs l).setArity) :=
    h.setIso ((W.inputs l).setType i) (Finsupp.single (γ.val i) 1)
  have hr : ∀ i, Copying.IsCopyRow (rows i) := fun i => hcopy _ _
  let u := CopyingTuplePartition.weight rows
  have hu : CompleteOrthogonalIdempotents u :=
    CopyingTuplePartition.complete_orthogonal_idempotents rows hr
  let Active := {c : CopyingTuplePartition.Index rows // u c ≠ 0}
  let w (c : Active) := u c.val
  have hw : CompleteOrthogonalIdempotents w := complete_orthogonal_idempotents_nonzero u hu
  have hadmissible (c : Active) : (fun i => (c.val i).val) ∈ allowed' l := by
    by_contra hc
    apply c.property
    change (∏ i, rows i ((c.val i).val)) = 0
    rw [← h.onSetTuple_single_coeff (W.inputs l).setType γ.val (fun i => (c.val i).val)]
    exact h.allowedTuple_coeff_eq_zero _ (allowed l) (allowed' l) (hallowed l)
      γ.val γ.property (fun i => (c.val i).val) hc
  let γ' (c : Active) : {δ // δ ∈ allowed' l} :=
    ⟨fun i => (c.val i).val, hadmissible c⟩
  have hs : ∀ c i, w c • h.setIso ((W.inputs l).setType i) (Finsupp.single (γ.val i) 1) =
      w c • Finsupp.single ((γ' c).val i) 1 :=
    fun c => CopyingTuplePartition.weight_smul_row rows hr c.val
  have he := formalResidual_comparison_partition h ops ops' hp setOps setOps' hset Q W
    allowed allowed' G l γ F w hw γ' hs
  have hec := congrArg (MvPolynomial.coeff m) he
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul] at hec
  change ψ (MvPolynomial.coeff m
    (formalResidual ops setOps Q (W.instantiate C allowed) G l γ F)) = _ at hec
  rw [hec]
  apply I.sum_mem
  intro c hc
  change algebraMap R _ (w c) * MvPolynomial.coeff m
    (formalResidual ops' setOps' Q (W.instantiate C' allowed')
      (fun l => (G l).comparison h) l (γ' c) F) ∈ I
  exact I.mul_mem_left _ (Ideal.subset_span ⟨l, γ' c, F, m, rfl⟩)

/-- Inversion on the original carriers induces inversion on the entire
small direct sum of relation quotients. -/
theorem quantityComparison_symm (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (Q : QuantitySignature k S J σ) :
    quantityComparison h.symm ops' ops (CarrierIso.preserves_symm h ops ops' hp) Q =
      (quantityComparison h ops ops' hp Q).symm := by
  unfold quantityComparison
  rw [DFinsupp.mapRange.linearEquiv_symm]
  apply congrArg DFinsupp.mapRange.linearEquiv
  funext i
  exact (Q.type i).comparisonIso_symm h ops ops' hp

/-- The coordinate maps constructed from opposite structure isomorphisms
are actual inverses; no ideal compatibility is used in this proof. -/
theorem quantityCoordinateComparison_inverse (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (Q : QuantitySignature k S J σ) :
    (quantityCoordinateComparison h.symm ops' ops (CarrierIso.preserves_symm h ops ops' hp) Q).toAlgHom.comp
      (quantityCoordinateComparison h ops ops' hp Q).toAlgHom =
    AlgHom.id R (SymmetricAlgebra R (quantityModule ops Q)) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change quantityCoordinateComparison h.symm ops' ops (CarrierIso.preserves_symm h ops ops' hp) Q
    (quantityCoordinateComparison h ops ops' hp Q (SymmetricAlgebra.ι R _ x)) =
      SymmetricAlgebra.ι R _ x
  rw [quantityCoordinateComparison_ι, quantityCoordinateComparison_ι,
    quantityComparison_symm h ops ops' hp Q, LinearEquiv.symm_apply_apply]

/-- Preservation of copying is automatically preserved by inversion of the
actual free-module isomorphism. This uses the genuine copying coalgebra. -/
theorem CarrierIso.preservesCopying_symm (h : CarrierIso C C')
    (hp : h.PreservesCopying) : h.symm.PreservesCopying := by
  intro j y
  let f := Copying.mapOfRows (R := R)
    ⟨fun x => h.setIso j (Finsupp.single x 1), hp j⟩
  have hf : f.toLinearMap = (h.setIso j).toLinearMap := by
    apply (Copying.stateBasis R (C.setCarrier j)).ext
    intro x
    exact Copying.mapOfRows_stateBasis _ x
  let e := CoalgEquiv.ofBijective (f := f) (by
    change Function.Bijective f.toLinearMap
    rw [hf]
    exact (h.setIso j).bijective)
  have he : e.toLinearEquiv = h.setIso j := by
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun f => f x) hf
  have hy := (Copying.isGroupLikeElem_iff_isCopyRow
    (e.symm (Copying.stateBasis R (C'.setCarrier j) y))).mp
      (IsGroupLikeElem.map e.symm
        ⟨Copying.counit_stateBasis R y, Copying.comul_stateBasis R y⟩)
  change Copying.IsCopyRow (e.toLinearEquiv.symm (Finsupp.single y 1)) at hy
  rw [he] at hy
  exact hy

/-- The free tuple comparison respects inversion of the original
primitive free-set isomorphisms. -/
theorem CarrierIso.onSetTuple_symm (h : CarrierIso C C')
    {ι : Type*} [Fintype ι] (j : ι → J) :
    h.symm.onSetTuple j = (h.onSetTuple j).symm := by
  classical
  unfold CarrierIso.onSetTuple
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_symm, LinearEquiv.symm_symm]
  rw [LinearEquiv.trans_assoc]
  rfl

/-- Preservation of the declared admissible input relation also follows
for the inverse actual structure isomorphism. -/
theorem CarrierIso.preservesAllowedTuples_symm (h : CarrierIso C C')
    {ι : Type*} [Fintype ι] (j : ι → J)
    (allowed : Set (∀ i, C.setCarrier (j i)))
    (allowed' : Set (∀ i, C'.setCarrier (j i)))
    (hp : h.PreservesAllowedTuples j allowed allowed') :
    h.symm.PreservesAllowedTuples j allowed' allowed := by
  change (admissibleTupleModule (R := R) _ allowed').map (h.symm.onSetTuple j).toLinearMap = _
  rw [h.onSetTuple_symm, ← hp, ← Submodule.map_comp]
  have hid : (h.onSetTuple j).symm.toLinearMap.comp (h.onSetTuple j).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact (h.onSetTuple j).symm_apply_apply x
  rw [hid, Submodule.map_id]

/-- Primitive set preservation stated on generators is the ordinary
linear-map commutative square on free tuple modules. -/
theorem CarrierIso.preservesSetOperations_linear (h : CarrierIso C C')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hp : h.PreservesSetOperations setOps setOps') (o : τ.Symbol) :
    (h.setIso (τ.output o)).toLinearMap.comp (Finsupp.lmapDomain R R (setOps.map o)) =
      (Finsupp.lmapDomain R R (setOps'.map o)).comp
        (h.onSetTuple (ι := Fin (τ.arity o)) (τ.input o)).toLinearMap := by
  apply (Copying.stateBasis R _).ext
  intro γ
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.lmapDomain_apply, Copying.stateBasis_apply, Finsupp.mapDomain_single] using hp o γ

/-- Inversion of the ordinary primitive set-map square is automatic; it
is not a separate Law-semantics compatibility premise. -/
theorem CarrierIso.preservesSetOperations_symm (h : CarrierIso C C')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hp : h.PreservesSetOperations setOps setOps') :
    h.symm.PreservesSetOperations setOps' setOps := by
  intro o γ
  change (h.setIso (τ.output o)).symm (Finsupp.single (setOps'.map o γ) 1) = _
  rw [h.onSetTuple_symm]
  apply (h.setIso (τ.output o)).injective
  rw [LinearEquiv.apply_symm_apply]
  have he := congrArg (fun f => f ((h.onSetTuple (τ.input o)).symm (Finsupp.single γ 1)))
    (h.preservesSetOperations_linear setOps setOps' hp o)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using he.symm


/-- Definition 6.9: the image of the full all-coefficient Law ideal is the
opposite full Law ideal. Both directions retain the ordinary structure maps,
copying structure and declared admissible tuple relation, before quantities. -/
theorem residualIdeal_comparison_map_eq (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps')
    (hcopy : h.PreservesCopying)
    (Q : QuantitySignature k S J σ) (W : WrittenQuantityLaws τ Q)
    (allowed : ∀ l, Set (∀ i, C.setCarrier ((W.inputs l).setType i)))
    (allowed' : ∀ l, Set (∀ i, C'.setCarrier ((W.inputs l).setType i)))
    (hallowed : ∀ l, h.PreservesAllowedTuples (W.inputs l).setType (allowed l) (allowed' l))
    (G : ∀ l, InputGenerators C (W.inputs l))
    (G' : ∀ l, InputGenerators C' (W.inputs l))
    (hG : ∀ l, (G l).Spans) (hG' : ∀ l, (G' l).Spans) :
    (residualIdeal ops setOps Q (W.instantiate C allowed) G).map
      (quantityCoordinateComparison h ops ops' hp Q).toRingHom =
    residualIdeal ops' setOps' Q (W.instantiate C' allowed') G' := by
  have hset' := h.preservesSetOperations_symm setOps setOps' hset
  have hcopy' := h.preservesCopying_symm hcopy
  have hallowed' (l : W.Law) :=
    h.preservesAllowedTuples_symm (W.inputs l).setType (allowed l) (allowed' l) (hallowed l)
  let ψ := quantityCoordinateComparison h ops ops' hp Q
  let ψ' := quantityCoordinateComparison h.symm ops' ops (CarrierIso.preserves_symm h ops ops' hp) Q
  have hf := residualIdeal_comparison_map_le h ops ops' hp setOps setOps' hset hcopy Q W
    allowed allowed' hallowed G
  rw [residualIdeal_generators_independent ops' setOps' Q (W.instantiate C' allowed')
    (fun l => (G l).comparison h) G' (fun l => (G l).comparison_spans h (hG l)) hG'] at hf
  have hb := residualIdeal_comparison_map_le h.symm ops' ops
    (CarrierIso.preserves_symm h ops ops' hp) setOps' setOps hset' hcopy' Q W
      allowed' allowed hallowed' G'
  rw [residualIdeal_generators_independent ops setOps Q (W.instantiate C allowed)
    (fun l => (G' l).comparison h.symm) G (fun l => (G' l).comparison_spans h.symm (hG' l)) hG] at hb
  apply le_antisymm hf
  have hb' := Ideal.map_mono (f := ψ.toRingHom) hb
  rw [Ideal.map_map] at hb'
  have hid : ψ.toRingHom.comp ψ'.toRingHom = RingHom.id _ := by
    have he := quantityCoordinateComparison_inverse h.symm ops' ops
      (CarrierIso.preserves_symm h ops ops' hp) Q
    apply RingHom.ext
    intro x
    have hx := congrArg (fun f => f x) he
    exact hx
  rw [hid, Ideal.map_id] at hb'
  exact hb'

/-- Definition 6.9: the independently defined universal semantics is
preserved by an ordinary structure isomorphism. All coefficient algebras and
all whole module inputs remain quantified in `UniversallyHolds`. -/
theorem universallyHolds_comparison_iff (h : CarrierIso C C')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ) (hp : h.Preserves ops ops')
    (setOps : PrimitiveSetInterpretation C τ)
    (setOps' : PrimitiveSetInterpretation C' τ)
    (hset : h.PreservesSetOperations setOps setOps')
    (hcopy : h.PreservesCopying)
    (Q : QuantitySignature k S J σ) (W : WrittenQuantityLaws τ Q)
    (allowed : ∀ l, Set (∀ i, C.setCarrier ((W.inputs l).setType i)))
    (allowed' : ∀ l, Set (∀ i, C'.setCarrier ((W.inputs l).setType i)))
    (hallowed : ∀ l, h.PreservesAllowedTuples (W.inputs l).setType (allowed l) (allowed' l))
    (q : QuantityCandidate ops' Q R) :
    (W.instantiate C allowed).UniversallyHolds ops setOps Q
      (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) ↔
    (W.instantiate C' allowed').UniversallyHolds ops' setOps' Q q := by
  let G : ∀ l, InputGenerators C (W.inputs l) := fun l => canonicalInputGenerators (W.inputs l)
  let G' : ∀ l, InputGenerators C' (W.inputs l) := fun l => canonicalInputGenerators (W.inputs l)
  have hG : ∀ l, (G l).Spans := fun l => canonicalInputGenerators_spans (W.inputs l)
  have hG' : ∀ l, (G' l).Spans := fun l => canonicalInputGenerators_spans (W.inputs l)
  let ψ := quantityCoordinateComparison h ops ops' hp Q
  have hI := residualIdeal_comparison_map_eq h ops ops' hp setOps setOps' hset
    hcopy Q W allowed allowed' hallowed G G' hG hG'
  rw [universallyHolds_iff_residualIdeal_le_ker ops setOps Q (W.instantiate C allowed) G hG,
    universallyHolds_iff_residualIdeal_le_ker ops' setOps' Q (W.instantiate C' allowed') G' hG']
  have hLift : SymmetricAlgebra.lift (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) =
      (SymmetricAlgebra.lift q).comp ψ.toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    change SymmetricAlgebra.lift (q.comp (quantityComparison h ops ops' hp Q).toLinearMap)
      (SymmetricAlgebra.ι R _ x) = SymmetricAlgebra.lift q (ψ (SymmetricAlgebra.ι R _ x))
    rw [SymmetricAlgebra.lift_ι_apply]
    rw [show ψ (SymmetricAlgebra.ι R _ x) =
      SymmetricAlgebra.ι R _ (quantityComparison h ops ops' hp Q x) from
        quantityCoordinateComparison_ι h ops ops' hp Q x, SymmetricAlgebra.lift_ι_apply]
    rfl
  have hker : RingHom.ker (SymmetricAlgebra.lift
      (q.comp (quantityComparison h ops ops' hp Q).toLinearMap)).toRingHom =
      (RingHom.ker (SymmetricAlgebra.lift q).toRingHom).comap ψ.toRingHom := by
    ext a
    change SymmetricAlgebra.lift (q.comp (quantityComparison h ops ops' hp Q).toLinearMap) a = 0 ↔
      SymmetricAlgebra.lift q (ψ a) = 0
    rw [hLift]
    rfl
  rw [hker, ← Ideal.map_le_iff_le_comap, hI]

/-- The comparison on all quantity summands preserves identity. -/
theorem quantityComparison_refl (C : AffineCarriers R S J)
    (ops : PrimitiveLinearInterpretation C σ) (Q : QuantitySignature k S J σ) :
    quantityComparison (CarrierIso.refl C) ops ops (CarrierIso.preserves_refl ops) Q =
      LinearEquiv.refl R (quantityModule ops Q) := by
  unfold quantityComparison
  change DFinsupp.mapRange.linearEquiv _ = LinearEquiv.refl R (Π₀ i, (Q.type i).module C ops)
  rw [← DFinsupp.mapRange.linearEquiv_refl]
  apply congrArg DFinsupp.mapRange.linearEquiv
  funext i
  exact (Q.type i).comparisonIso_refl C ops

/-- The small direct sum of the original quantity types obeys the cocycle
law used to descend quantity modules across structural charts. -/
theorem quantityComparison_trans {C'' : AffineCarriers R S J}
    (h : CarrierIso C C') (h' : CarrierIso C' C'')
    (ops : PrimitiveLinearInterpretation C σ)
    (ops' : PrimitiveLinearInterpretation C' σ)
    (ops'' : PrimitiveLinearInterpretation C'' σ)
    (hp : h.Preserves ops ops') (hp' : h'.Preserves ops' ops'')
    (Q : QuantitySignature k S J σ) :
    quantityComparison (h.trans h') ops ops''
      (CarrierIso.preserves_trans h h' ops ops' ops'' hp hp') Q =
    (quantityComparison h ops ops' hp Q).trans (quantityComparison h' ops' ops'' hp' Q) := by
  unfold quantityComparison
  rw [← DFinsupp.mapRange.linearEquiv_trans]
  apply congrArg DFinsupp.mapRange.linearEquiv
  funext i
  exact (Q.type i).comparisonIso_trans h h' ops ops' ops'' hp hp'


end SHIGURE.StackQuantities
